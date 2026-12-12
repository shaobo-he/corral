using System;
using System.Collections.Generic;
using System.Linq;
using Microsoft.Boogie;

namespace CoreLib
{
    // /outlineDivMod. Moves every assignment whose right-hand side uses integer division or modulo into a
    // procedure:
    //
    //     x := e;      becomes      call x := $outlined.k(v1, ..., vn);
    //
    // where v1..vn are the locals and parameters e mentions and the procedure's body is the assignment.
    // The program means the same. Stratified inlining then treats the expression like any other callee: it
    // is put into the query only when it is inlined, and with /pathSlicing that is only when a
    // counterexample depends on its value.
    //
    // Assignments whose right-hand sides differ only in the names of v1..vn share one procedure, so the
    // program gains a procedure per kind of expression and not per assignment. A right-hand side that
    // mentions no variable is left where it is: it is a constant.
    public static class OutlineArithmetic
    {
        // Returns the number of assignments moved; `procedures` is the number of procedures added.
        public static int Run(Program program, out int procedures)
        {
            var costly = CostlyFunctions(program);
            var added = new List<Declaration>();
            var shared = new Dictionary<string, Procedure>();
            int count = 0;

            foreach (var impl in program.Implementations.ToList())
            {
                foreach (var block in impl.Blocks)
                {
                    for (int i = 0; i < block.Cmds.Count; i++)
                    {
                        if (!(block.Cmds[i] is AssignCmd assign) || assign.Lhss.Count != 1) continue;
                        if (!(assign.Lhss[0] is SimpleAssignLhs lhs) || lhs.AssignedVariable.Decl == null) continue;
                        var target = lhs.AssignedVariable.Decl;
                        if (target.TypedIdent.Type.IsMap) continue;
                        var rhs = assign.Rhss[0];
                        var scan = new Scan(costly);
                        scan.VisitExpr(rhs);
                        if (!scan.Costly || scan.Binder || scan.Vars.Count == 0) continue;

                        var actuals = scan.Vars.Where(v => !(v is GlobalVariable) && !(v is Constant)).Distinct().ToList();

                        // The procedure's parameters are a0, a1, ... and its result is r; its body reads the
                        // globals of e under their own names. Leave the assignment alone if the names clash.
                        var globals = new HashSet<string>(scan.Vars.Where(v => v is GlobalVariable || v is Constant).Select(v => v.Name));
                        if (globals.Contains("r") || Enumerable.Range(0, actuals.Count).Any(k => globals.Contains("a" + k)))
                            continue;

                        var implFormals = new List<Variable>();
                        var implSubst = new Dictionary<Variable, Expr>();
                        for (int k = 0; k < actuals.Count; k++)
                        {
                            implFormals.Add(new Formal(Token.NoToken,
                                new TypedIdent(Token.NoToken, "a" + k, actuals[k].TypedIdent.Type), true));
                            implSubst[actuals[k]] = Expr.Ident(implFormals[k]);
                        }
                        var value = Substituter.Apply(Substituter.SubstitutionFromDictionary(implSubst), rhs);

                        // the expression over a0, a1, ..., with their types and the type of the result
                        var kind = string.Join(",", implFormals.Select(f => f.TypedIdent.Type.ToString())) + "->" +
                                   target.TypedIdent.Type + ":" + value;
                        if (!shared.TryGetValue(kind, out var proc))
                        {
                            var name = "$outlined." + shared.Count;
                            Formal Result() => new Formal(Token.NoToken,
                                new TypedIdent(Token.NoToken, "r", target.TypedIdent.Type), false);
                            var formals = implFormals.Select(f => (Variable)new Formal(Token.NoToken,
                                new TypedIdent(Token.NoToken, f.Name, f.TypedIdent.Type), true)).ToList();
                            proc = new Procedure(Token.NoToken, name, new List<TypeVariable>(), formals,
                                new List<Variable> { Result() }, false, new List<Requires>(), new List<Requires>(),
                                new List<Ensures>(), new List<MeasureCmd>(), new List<IdentifierExpr>());

                            var implResult = Result();
                            var body = new Block(Token.NoToken, "start", new List<Cmd>
                            {
                                new AssignCmd(Token.NoToken,
                                    new List<AssignLhs> { new SimpleAssignLhs(Token.NoToken, Expr.Ident(implResult)) },
                                    new List<Expr> { value })
                            }, new ReturnCmd(Token.NoToken));
                            var outlined = new Implementation(Token.NoToken, name, new List<TypeVariable>(), implFormals,
                                new List<Variable> { implResult }, new List<Variable>(), new List<Block> { body });
                            outlined.Proc = proc;
                            added.Add(proc);
                            added.Add(outlined);
                            shared[kind] = proc;
                        }

                        var call = new CallCmd(assign.tok, proc.Name, actuals.Select(v => (Expr)Expr.Ident(v)).ToList(),
                            new List<IdentifierExpr> { Expr.Ident(target) });
                        call.Proc = proc;
                        block.Cmds[i] = call;
                        count++;
                    }
                }
            }

            program.AddTopLevelDeclarations(added);
            procedures = shared.Count;
            return count;
        }

        // integer division and modulo, and every function whose body uses one of them
        private static HashSet<Function> CostlyFunctions(Program program)
        {
            var costly = new HashSet<Function>();
            foreach (var fn in program.Functions)
            {
                var builtin = QKeyValue.FindStringAttribute(fn.Attributes, "builtin");
                if (builtin == "mod" || builtin == "div" || builtin == "rem") costly.Add(fn);
            }

            bool changed = true;
            while (changed)
            {
                changed = false;
                foreach (var fn in program.Functions)
                {
                    if (fn.Body == null || costly.Contains(fn)) continue;
                    var scan = new Scan(costly);
                    scan.VisitExpr(fn.Body);
                    if (!scan.Costly) continue;
                    costly.Add(fn);
                    changed = true;
                }
            }
            return costly;
        }

        private sealed class Scan : ReadOnlyVisitor
        {
            private readonly HashSet<Function> costly;
            public bool Costly, Binder;
            public readonly List<Variable> Vars = new List<Variable>();

            public Scan(HashSet<Function> costly)
            {
                this.costly = costly;
            }

            public override Expr VisitNAryExpr(NAryExpr node)
            {
                if (node.Fun is FunctionCall fc && fc.Func != null && costly.Contains(fc.Func)) Costly = true;
                if (node.Fun is BinaryOperator op &&
                    (op.Op == BinaryOperator.Opcode.Div || op.Op == BinaryOperator.Opcode.Mod))
                    Costly = true;
                return base.VisitNAryExpr(node);
            }

            public override Expr VisitIdentifierExpr(IdentifierExpr node)
            {
                if (node.Decl != null) Vars.Add(node.Decl);
                return base.VisitIdentifierExpr(node);
            }

            public override Expr VisitExpr(Expr node)
            {
                if (node is BinderExpr || node is CodeExpr || node is LetExpr || node is OldExpr) Binder = true;
                return base.VisitExpr(node);
            }
        }
    }
}
