using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using Microsoft.BaseTypes;
using Microsoft.Boogie;
using Microsoft.Boogie.VCExprAST;
using VC;
using cba.Util;
using Outcome = VC.VcOutcome;

namespace CoreLib
{
    // /outlineDivMod:byValue
    //
    // /outlineDivMod moves an assignment that uses div or mod into a procedure,
    //
    //     call x := $outlined.k(v1, ..., vn);        procedure $outlined.k: r := e(a1, ..., an)
    //
    // and the search puts e into the query when it inlines the call. A query with several such expressions
    // can take the solver very long, although one set of values for v1..vn is all a counterexample needs.
    //
    // With this option, inlining such a call puts
    //
    //     x == F.k(v1, ..., vn)
    //
    // into the query instead, F.k a function the solver knows nothing about: equal arguments give equal
    // results, and nothing more is known. The copies of $outlined.k that Corral makes for a counterexample's
    // path share F.k. Every query is then weaker than with e, so "no counterexample" answers stand, and a
    // counterexample found with F.k is only a potential one, as one found with some variables untracked.
    //
    // The values of F.k matter only where Corral checks such a counterexample with all variables, to tell
    // a true bug from a false one. There a counterexample that still needs open calls is handed on as it
    // is, and those calls are inlined whatever the values of F.k on its path. Otherwise it is taken only
    // if, at every such call on its path, the value it has for x is the value of e at its values for
    // v1..vn; e is evaluated here, on numbers. Where values differ:
    //
    //   1. the real ones are added as facts, F.k(c1, ..., cn) == c, which hold in every execution;
    //   2. the query is asked again with the arguments of the calls on the path, up to and including the
    //      first one with a wrong value, kept as they are. That call is then right, and later ones are
    //      corrected the same way, so this goes down the path;
    //   3. if no counterexample is left, that is because of the arguments kept or because there is none.
    //      The arguments are free again, and the query is asked again, for a counterexample with others.
    //      This counts against the call corrected last. Once that has happened to a call as many times as e
    //      has div and mod operations, the call gets e itself, as without the option: a value costs the
    //      solver one equation, e costs it that many operations.
    //
    // Each round of step 2 keeps one more call, and the count of step 3 is bounded, so this ends. If the
    // path is then ruled out, the procedures that had a value corrected have e in every query from then on:
    // the next search cannot find the path again, whether or not more variables are tracked.
    //
    // An expression with a single div or mod operation is not handled this way at all: its call is inlined
    // as without the option. Operations are counted as the solver meets them: one that occurs several times
    // on the same arguments once, and at an if-then-else those of the condition and of one branch.
    //
    // This is done for an expression over integer and Boolean parameters that can be evaluated: arithmetic,
    // comparisons, if-then-else, and functions that have a body or are div, mod or rem.
    internal sealed class OutlinedValues
    {
        // an outlined expression: e over its parameters, and the function that stands for it
        private sealed class Kind
        {
            public List<Variable> Params;
            public Expr Value;
            public Function Fn;
            public string Base; // the name of the procedure Corral copied it from, if it is a copy
            public int Size; // the div, mod and rem operations of Value, see Operations
        }

        // an inlined call of one
        private sealed class Call
        {
            public Kind Kind;
            public List<VCExpr> Args;
            public VCExpr Result;
            public VCExpr Body; // the callee's formula under the call's guard
            public bool Real;   // Body is in the solver
            public int Depth;   // solver depth at which the call was inlined
            public int Failed;  // times no counterexample was left with its corrected value and the arguments kept
        }

        // a call on the path of the model being read
        private sealed class Seen
        {
            public Call Call;
            public List<object> Args; // BigInteger or bool; null if a value could not be read
            public object Result;
            public object Real;       // the value of e; null if it could not be computed
            public bool Wrong;
        }

        // an assertion made above the solver's base level: it is made again when that level is popped
        private sealed class Kept
        {
            public VCExpr What;
            public int Depth;
            public Call Of; // the call whose body this is
        }

        private readonly StratifiedInlining si;
        private readonly Dictionary<string, Kind> kinds = new Dictionary<string, Kind>();
        private readonly Dictionary<StratifiedCallSite, Call> calls = new Dictionary<StratifiedCallSite, Call>();
        private readonly List<Kept> kept = new List<Kept>();
        private readonly int globals;
        private int depth;

        // set while the search runs
        public bool Active;
        // whether the values of a counterexample are compared with the real ones (the check of a path)
        public bool Checking;

        // the procedures that have their expression in every query, from the check of a path that needed it
        private static readonly HashSet<string> needExpression = new HashSet<string>();
        private static bool newExpressions;

        // whether a procedure has been added to them since the last call
        public static bool TakeNewExpressions()
        {
            var r = newExpressions;
            newExpressions = false;
            return r;
        }

        // for the statistics line
        public int Calls, Passed, Rejected, Bodies;
        public readonly System.Diagnostics.Stopwatch Time = new System.Diagnostics.Stopwatch();

        private ProverInterface prover { get { return si.prover; } }
        private VCExpressionGenerator gen { get { return si.prover.VCExprGen; } }

        public OutlinedValues(StratifiedInlining si, Program program)
        {
            this.si = si;
            globals = program.GlobalVariables.Count();
            var bodies = new HashSet<string>(program.Implementations.Select(i => i.Name));
            var shared = new Dictionary<string, Function>();
            foreach (var impl in program.Implementations)
            {
                var kind = Recognise(impl, bodies);
                if (kind == null) continue;
                kinds[impl.Name] = kind;
                Function fn;
                if (shared.TryGetValue(kind.Base, out fn) && Same(fn, kind.Fn)) kind.Fn = fn;
                else shared[kind.Base] = kind.Fn;
            }
        }

        // one line of statistics for the run that just ended, and a fresh count
        public void Report(string what)
        {
            Console.WriteLine(
                "Div/mod by value ({0}): {1} calls stood as functions, {2} counterexamples with a wrong value handed on for their open calls, {3} rejected, {4} calls given their expression, {5:F1} s",
                what, Calls, Passed, Rejected, Bodies, Time.Elapsed.TotalSeconds);
            Calls = Passed = Rejected = Bodies = 0;
            Time.Reset();
        }

        // whether some inlined call still stands as a function
        public bool Any { get { return calls.Values.Any(c => !c.Real); } }

        /****************************************
        *        The outlined expressions       *
        ****************************************/

        // `impl` as written by OutlineArithmetic: one assignment of an expression over the parameters to
        // the result. The copies Corral makes for a counterexample's path also call a procedure that has no
        // body and no effect (corral_fix_context).
        private static Kind Recognise(Implementation impl, HashSet<string> bodies)
        {
            if (!impl.Name.StartsWith("$outlined.")) return null;
            if (impl.Blocks.Count != 1 || impl.OutParams.Count != 1 || impl.LocVars.Count != 0) return null;
            if (!(impl.Blocks[0].TransferCmd is ReturnCmd)) return null;
            AssignCmd assign = null;
            foreach (var cmd in impl.Blocks[0].Cmds)
            {
                if (cmd is AssumeCmd a && a.Expr is LiteralExpr l && l.IsTrue) continue;
                if (cmd is CallCmd c && c.Proc != null && !bodies.Contains(c.callee) && c.Outs.Count == 0 &&
                    c.Proc.Modifies.Count == 0 && c.Proc.Ensures.Count == 0) continue;
                if (assign != null || !(cmd is AssignCmd)) return null;
                assign = (AssignCmd)cmd;
            }
            if (assign == null || assign.Lhss.Count != 1) return null;
            var lhs = assign.Lhss[0] as SimpleAssignLhs;
            if (lhs == null || lhs.AssignedVariable.Decl != impl.OutParams[0]) return null;
            if (!Plain(impl.OutParams[0]) || impl.InParams.Any(p => !Plain(p))) return null;
            var value = assign.Rhss[0];
            if (!Evaluable(value, new HashSet<Variable>(impl.InParams), 0)) return null;

            var ins = impl.InParams.Select((p, i) => (Variable)new Formal(Token.NoToken,
                new TypedIdent(Token.NoToken, "a" + i, p.TypedIdent.Type), true)).ToList();
            var res = new Formal(Token.NoToken,
                new TypedIdent(Token.NoToken, "r", impl.OutParams[0].TypedIdent.Type), false);
            var name = System.Text.RegularExpressions.Regex.Replace(impl.Name, @"(_trace_\d+)+$", "");
            return new Kind
            {
                Params = impl.InParams.ToList(),
                Value = value,
                Base = name,
                Fn = new Function(Token.NoToken, name + ".value", ins, res),
                Size = Math.Max(1, Operations(value, new Dictionary<Variable, string>()).Count)
            };
        }

        // The div, mod and rem operations of `e`, those of the bodies of the functions it applies included,
        // as the solver meets them in one case: an operation on the same arguments counts once, and at an
        // if-then-else only those of the condition and of the branch that has more count. (A 64-bit "and"
        // written bit by bit has 128; a shift by a variable amount, written as a choice among 64 divisions,
        // has three.)
        private static HashSet<string> Operations(Expr e, Dictionary<Variable, string> actuals)
        {
            var ops = new HashSet<string>();
            var nary = e as NAryExpr;
            if (nary == null) return ops;
            if (nary.Fun is IfThenElse)
            {
                ops.UnionWith(Operations(nary.Args[0], actuals));
                var then = Operations(nary.Args[1], actuals);
                var otherwise = Operations(nary.Args[2], actuals);
                ops.UnionWith(then.Count >= otherwise.Count ? then : otherwise);
                return ops;
            }
            foreach (var arg in nary.Args) ops.UnionWith(Operations(arg, actuals));
            var fc = nary.Fun as FunctionCall;
            var bop = nary.Fun as BinaryOperator;
            if (fc != null && fc.Func.Body != null)
            {
                var inner = new Dictionary<Variable, string>();
                for (int i = 0; i < nary.Args.Count; i++) inner[fc.Func.InParams[i]] = Text(nary.Args[i], actuals);
                ops.UnionWith(Operations(fc.Func.Body, inner));
            }
            else if (fc != null || (bop != null && (bop.Op == BinaryOperator.Opcode.Div || bop.Op == BinaryOperator.Opcode.Mod)))
            {
                ops.Add(Text(e, actuals));
            }
            return ops;
        }

        // e as text, the parameters of the function it is in replaced by their arguments
        private static string Text(Expr e, Dictionary<Variable, string> actuals)
        {
            var id = e as IdentifierExpr;
            if (id != null)
            {
                string actual;
                return id.Decl != null && actuals.TryGetValue(id.Decl, out actual) ? actual : id.Name;
            }
            var nary = e as NAryExpr;
            if (nary == null) return e.ToString();
            return nary.Fun.FunctionName + "(" + string.Join(",", nary.Args.Select(a => Text(a, actuals))) + ")";
        }

        // whether two functions take and give the same types
        private static bool Same(Function f, Function g)
        {
            if (f.InParams.Count != g.InParams.Count) return false;
            for (int i = 0; i < f.InParams.Count; i++)
                if (!f.InParams[i].TypedIdent.Type.Equals(g.InParams[i].TypedIdent.Type)) return false;
            return f.OutParams[0].TypedIdent.Type.Equals(g.OutParams[0].TypedIdent.Type);
        }

        private static bool Plain(Variable v)
        {
            var t = v.TypedIdent.Type;
            return t.IsInt || t.IsBool;
        }

        // whether Eval knows every construct of `e`
        private static bool Evaluable(Expr e, HashSet<Variable> bound, int depth)
        {
            if (depth > 64) return false;
            if (e is LiteralExpr lit) return lit.isBigNum || lit.isBool;
            if (e is IdentifierExpr id) return id.Decl != null && bound.Contains(id.Decl);
            var nary = e as NAryExpr;
            if (nary == null) return false;
            if (nary.Fun is FunctionCall fc)
            {
                if (fc.Func == null) return false;
                if (fc.Func.Body != null)
                {
                    if (!Evaluable(fc.Func.Body, new HashSet<Variable>(fc.Func.InParams), depth + 1)) return false;
                }
                else
                {
                    var builtin = QKeyValue.FindStringAttribute(fc.Func.Attributes, "builtin");
                    if (builtin != "div" && builtin != "mod" && builtin != "rem") return false;
                    if (nary.Args.Count != 2) return false;
                }
            }
            else if (nary.Fun is BinaryOperator bop)
            {
                switch (bop.Op)
                {
                    case BinaryOperator.Opcode.Add:
                    case BinaryOperator.Opcode.Sub:
                    case BinaryOperator.Opcode.Mul:
                    case BinaryOperator.Opcode.Div:
                    case BinaryOperator.Opcode.Mod:
                    case BinaryOperator.Opcode.Eq:
                    case BinaryOperator.Opcode.Neq:
                    case BinaryOperator.Opcode.Gt:
                    case BinaryOperator.Opcode.Ge:
                    case BinaryOperator.Opcode.Lt:
                    case BinaryOperator.Opcode.Le:
                    case BinaryOperator.Opcode.And:
                    case BinaryOperator.Opcode.Or:
                    case BinaryOperator.Opcode.Imp:
                    case BinaryOperator.Opcode.Iff:
                        break;
                    default:
                        return false;
                }
            }
            else if (nary.Fun is UnaryOperator || nary.Fun is IfThenElse)
            {
            }
            else
            {
                return false;
            }
            return nary.Args.All(a => Evaluable(a, bound, depth));
        }

        // thrown where the value of an expression is not fixed: division by zero
        private sealed class NoValue : Exception
        {
        }

        // The value of `e` (BigInteger or bool) with the given values for its variables. div, mod and rem are
        // those of the solver: the remainder of mod is never negative.
        private static object Eval(Expr e, Dictionary<Variable, object> env)
        {
            if (e is LiteralExpr lit)
            {
                if (lit.isBool) return lit.asBool;
                return lit.asBigNum.ToBigInteger;
            }
            if (e is IdentifierExpr id) return env[id.Decl];
            var nary = (NAryExpr)e;
            if (nary.Fun is IfThenElse)
                return (bool)Eval(nary.Args[0], env) ? Eval(nary.Args[1], env) : Eval(nary.Args[2], env);
            if (nary.Fun is FunctionCall fc)
            {
                if (fc.Func.Body != null)
                {
                    var inner = new Dictionary<Variable, object>();
                    for (int i = 0; i < fc.Func.InParams.Count; i++) inner[fc.Func.InParams[i]] = Eval(nary.Args[i], env);
                    return Eval(fc.Func.Body, inner);
                }
                var x = (BigInteger)Eval(nary.Args[0], env);
                var y = (BigInteger)Eval(nary.Args[1], env);
                switch (QKeyValue.FindStringAttribute(fc.Func.Attributes, "builtin"))
                {
                    case "div": return Div(x, y);
                    case "mod": return Mod(x, y);
                    default: return y.Sign >= 0 ? Mod(x, y) : -Mod(x, y);
                }
            }
            if (nary.Fun is UnaryOperator uop)
            {
                var v = Eval(nary.Args[0], env);
                return uop.Op == UnaryOperator.Opcode.Not ? (object)!(bool)v : -(BigInteger)v;
            }
            var op = ((BinaryOperator)nary.Fun).Op;
            switch (op)
            {
                case BinaryOperator.Opcode.And: return (bool)Eval(nary.Args[0], env) && (bool)Eval(nary.Args[1], env);
                case BinaryOperator.Opcode.Or: return (bool)Eval(nary.Args[0], env) || (bool)Eval(nary.Args[1], env);
                case BinaryOperator.Opcode.Imp: return !(bool)Eval(nary.Args[0], env) || (bool)Eval(nary.Args[1], env);
            }
            var l = Eval(nary.Args[0], env);
            var r = Eval(nary.Args[1], env);
            switch (op)
            {
                case BinaryOperator.Opcode.Eq: return l.Equals(r);
                case BinaryOperator.Opcode.Neq: return !l.Equals(r);
                case BinaryOperator.Opcode.Iff: return (bool)l == (bool)r;
            }
            var a = (BigInteger)l;
            var b = (BigInteger)r;
            switch (op)
            {
                case BinaryOperator.Opcode.Add: return a + b;
                case BinaryOperator.Opcode.Sub: return a - b;
                case BinaryOperator.Opcode.Mul: return a * b;
                case BinaryOperator.Opcode.Div: return Div(a, b);
                case BinaryOperator.Opcode.Mod: return Mod(a, b);
                case BinaryOperator.Opcode.Gt: return a > b;
                case BinaryOperator.Opcode.Ge: return a >= b;
                case BinaryOperator.Opcode.Lt: return a < b;
                default: return a <= b;
            }
        }

        private static BigInteger Mod(BigInteger x, BigInteger y)
        {
            if (y.IsZero) throw new NoValue();
            var r = BigInteger.Remainder(x, y);
            return r.Sign < 0 ? r + BigInteger.Abs(y) : r;
        }

        private static BigInteger Div(BigInteger x, BigInteger y)
        {
            return (x - Mod(x, y)) / y;
        }

        /****************************************
        *          Inlining and the stack       *
        ****************************************/

        // Called when the search inlines `scs`, whose callee's formula under the call's guard is `body`.
        // Returns what to put into the query in its place, or null for `body` itself.
        public VCExpr Inline(StratifiedCallSite scs, StratifiedVC callee, VCExpr body)
        {
            Kind kind;
            if (!Active || !kinds.TryGetValue(callee.info.Implementation.Name, out kind)) return null;
            // one operation: a value would cost the solver as much as the expression does
            if (kind.Size < 2 || needExpression.Contains(kind.Base)) return null;
            int n = kind.Params.Count;
            if (scs.interfaceExprs.Count != globals + n + 1) return null;
            var call = new Call
            {
                Kind = kind,
                Args = scs.interfaceExprs.Skip(globals).Take(n).ToList(),
                Result = scs.interfaceExprs[globals + n],
                Body = body,
                Depth = depth
            };
            calls[scs] = call;
            Calls++;
            return gen.Implies(scs.callSiteExpr, gen.Eq(call.Result, gen.Function(kind.Fn, call.Args)));
        }

        // whether the callee of `scs` is an outlined expression handled here
        public bool Handles(StratifiedCallSite scs)
        {
            return calls.ContainsKey(scs);
        }

        public void Pushed()
        {
            depth++;
        }

        public void Popped()
        {
            depth--;
            foreach (var scs in calls.Where(kv => kv.Value.Depth > depth).Select(kv => kv.Key).ToList()) calls.Remove(scs);
            kept.RemoveAll(k => k.Of != null && k.Of.Depth > depth);
            foreach (var k in kept)
            {
                if (k.Depth <= depth) continue;
                prover.Assert(k.What, true);
                k.Depth = depth;
            }
        }

        private void Keep(VCExpr what, Call of)
        {
            prover.Assert(what, true);
            kept.Add(new Kept { What = what, Depth = depth, Of = of });
        }

        private void GiveBody(Call call)
        {
            if (call.Real) return;
            call.Real = true;
            Bodies++;
            Keep(call.Body, call);
        }

        /****************************************
        *            Reading a model            *
        ****************************************/

        private VCExpr Literal(object v)
        {
            if (v is bool) return (bool)v ? VCExpressionGenerator.True : VCExpressionGenerator.False;
            return gen.Integer(BigNum.FromBigInt((BigInteger)v));
        }

        private object Value(VCExpr e)
        {
            object v;
            try
            {
                v = prover.Evaluate(e).GetAwaiter().GetResult();
            }
            catch (ProverInterface.VCExprEvaluationException)
            {
                return null;
            }
            if (v is bool) return v;
            if (v is BigNum) return ((BigNum)v).ToBigInteger;
            return null;
        }

        // the handled calls on the path of the solver's model, in the order of the path
        private List<Seen> Read(StratifiedVC root)
        {
            var path = new List<Seen>();
            Walk(root, path);
            foreach (var s in path)
            {
                s.Args = s.Call.Args.Select(Value).ToList();
                s.Result = Value(s.Call.Result);
                if (s.Call.Real) continue;
                if (s.Result == null || s.Args.Any(a => a == null))
                {
                    s.Wrong = true;
                    continue;
                }
                var env = new Dictionary<Variable, object>();
                for (int i = 0; i < s.Args.Count; i++) env[s.Call.Kind.Params[i]] = s.Args[i];
                try
                {
                    s.Real = Eval(s.Call.Kind.Value, env);
                }
                catch (NoValue)
                {
                    s.Wrong = true;
                    continue;
                }
                s.Wrong = !s.Real.Equals(s.Result);
            }
            return path;
        }

        private void Walk(StratifiedVC svc, List<Seen> path)
        {
            var block = svc.info.Implementation.Blocks[0];
            var seen = new HashSet<Block>();
            while (block != null && seen.Add(block))
            {
                List<StratifiedCallSite> sites;
                if (svc.callSites.TryGetValue(block, out sites))
                {
                    foreach (var scs in sites)
                    {
                        Call call;
                        StratifiedVC callee;
                        if (calls.TryGetValue(scs, out call)) path.Add(new Seen { Call = call });
                        else if (si.attachedVC.TryGetValue(scs, out callee)) Walk(callee, path);
                    }
                }
                var gc = block.TransferCmd as GotoCmd;
                if (gc == null) break;
                block = gc.LabelTargets.FirstOrDefault(succ => si.Taken(svc, succ));
            }
        }

        /****************************************
        *               The check               *
        ****************************************/

        // the kinds that had a value corrected in this check
        private readonly HashSet<string> corrected = new HashSet<string>();

        // At the end of the check of a path. A path that is not an execution must not come back, and the
        // facts are gone after the check, so the kinds that were corrected have their expression from now on.
        public void Finish(bool execution)
        {
            if (execution) return;
            foreach (var k in corrected)
                if (needExpression.Add(k)) newExpressions = true;
        }

        // The answer to the query in the solver, a counterexample being one whose values are the real ones.
        // Where values are wrong, the real ones are added as facts, F(args) = value, and the query is asked
        // again with the arguments of the calls up to the first wrong one kept as they are. That call is then
        // right, so this goes down the path. If no counterexample is left, the arguments are free again, and
        // that call gets its expression once this has happened to it as often as the expression has operations.
        public Outcome Check(ProverInterface.ErrorHandler reporter, StratifiedVC root)
        {
            var handler = new Handler(this, reporter, root);
            HashSet<Call> kept = null; // the calls whose arguments are asserted, one level up
            Call last = null;          // the one that was wrong last
            while (true)
            {
                handler.Path = null;
                var outcome = si.CheckOnce(handler);
                var path = handler.Path;
                var taken = outcome != Outcome.Errors || path == null;
                Seen first = taken ? null : path.First(s => s.Wrong);
                // it cannot be corrected: its value could not be read, or it was corrected with these arguments
                var give = !taken && (first.Real == null || (kept != null && kept.Contains(first.Call)));
                if (kept != null && (taken || give))
                {
                    si.PopScope();
                    kept = null;
                    if (outcome == Outcome.Correct)
                    {
                        if (++last.Failed >= last.Kind.Size) GiveExpression(last);
                        continue;
                    }
                }
                if (taken) return outcome;

                Rejected++;
                foreach (var s in path)
                {
                    if (!s.Wrong || s.Real == null) continue;
                    corrected.Add(s.Call.Kind.Base);
                    Keep(gen.Eq(gen.Function(s.Call.Kind.Fn, s.Args.Select(Literal).ToList()), Literal(s.Real)), null);
                }
                if (give)
                {
                    GiveExpression(first.Call);
                    continue;
                }
                if (kept == null)
                {
                    si.PushScope();
                    kept = new HashSet<Call>();
                }
                foreach (var s in path)
                {
                    if (kept.Add(s.Call))
                    {
                        for (int j = 0; j < s.Args.Count; j++)
                            if (s.Args[j] != null) prover.Assert(gen.Eq(s.Call.Args[j], Literal(s.Args[j])), true);
                    }
                    if (s == first) break;
                }
                last = first.Call;
            }
        }

        private void GiveExpression(Call call)
        {
            GiveBody(call);
            if (needExpression.Add(call.Kind.Base)) newExpressions = true;
        }

        private sealed class Handler : ProverInterface.ErrorHandler
        {
            private readonly OutlinedValues owner;
            private readonly ProverInterface.ErrorHandler inner;
            private readonly StratifiedVC root;

            // the calls on the path of a counterexample that was about to be taken and has a wrong value;
            // null if the model was handed on
            public List<Seen> Path;

            public Handler(OutlinedValues owner, ProverInterface.ErrorHandler inner, StratifiedVC root)
                : base(BoogieUtil.BoogieOptions)
            {
                this.owner = owner;
                this.inner = inner;
                this.root = root;
            }

            public override void OnModel(IList<string> labels, Model model, SolverOutcome proverOutcome)
            {
                if (proverOutcome == SolverOutcome.Invalid)
                {
                    owner.Time.Start();
                    List<Seen> path;
                    try
                    {
                        path = owner.Read(root);
                    }
                    finally
                    {
                        owner.Time.Stop();
                    }
                    if (path.Any(s => s.Wrong))
                    {
                        // An overapproximate query: the counterexample may still need open calls. Then it is
                        // handed on, whatever its values, and the search inlines them.
                        var r = inner as StratifiedInliningErrorReporter;
                        if (r != null && r.sliceOverQuery)
                        {
                            r.hold = true;
                            try
                            {
                                inner.OnModel(labels, model, proverOutcome);
                            }
                            finally
                            {
                                r.hold = false;
                            }
                            if (!r.sliceAccepted && r.callSitesToExpand != null && r.callSitesToExpand.Count > 0)
                            {
                                owner.Passed++;
                                return;
                            }
                            // it would be taken as it is
                            r.sliceAccepted = false;
                            r.callSitesToExpand = new List<StratifiedCallSite>();
                        }
                        Path = path;
                        return;
                    }
                }
                inner.OnModel(labels, model, proverOutcome);
            }

            public override void AddCoveredElement(TrackedNodeComponent elt) { inner.AddCoveredElement(elt); }
            public override int StartingProcId() { return inner.StartingProcId(); }
            public override void OnResourceExceeded(string message, IEnumerable<Tuple<AssertCmd, TransferCmd>> assertCmds = null)
            {
                inner.OnResourceExceeded(message, assertCmds);
            }
            public override void OnProverWarning(string message) { inner.OnProverWarning(message); }
            public override void OnProverError(string message) { inner.OnProverError(message); }
            public override Absy Label2Absy(string label) { return inner.Label2Absy(label); }
        }
    }
}
