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
    // into the query instead, F.k a function the solver knows nothing about. Every query is then weaker
    // than with e, so "no counterexample" answers stand. A counterexample is taken only if, at every such
    // call on its path, the value it has for x is the value of e at its values for v1..vn; e is evaluated
    // here, on numbers. Where a value differs:
    //
    //   1. the true value at those arguments is added as a fact,  F.k(c1, ..., cn) == c,  which holds in
    //      every execution;
    //   2. a call gets e itself, as without the option, once it has had a wrong value in as many
    //      counterexamples as e has div and mod operations: a value costs the solver one equation, e costs
    //      it that many operations;
    //   3. if no call got e, the query is asked once with the arguments of the calls on the path, up to and
    //      including the first one with a wrong value, kept as they are: is there a counterexample that
    //      starts the same way? Its answer is treated like any other, except that "no" only means: ask
    //      again without the arguments kept.
    //
    // Every counterexample with a wrong value counts against a call in step 2, so the loop ends. An
    // expression with a single div or mod operation is not handled this way at all: its call is inlined as
    // without the option. Operations are counted as the solver meets them: one that occurs several times
    // on the same arguments once, and at an if-then-else those of the condition and of one branch.
    //
    // The queries of FindLeastToVerify differ in step 3. Each asks whether a set of tracked variables rules
    // a path out, and a "no" that is not needed only makes the caller track more variables. With some
    // variables untracked the arguments of a call are often free, and step 3 would then correct one value
    // after another. So there, if no call got e, the query is asked again, until a call that already had a
    // value corrected is the first wrong one again; then the answer is "no" (see Refining).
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
            public int Wrong;   // counterexamples in which it had a wrong value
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
            public Call Of; // the call whose body this is, or null for a fact
        }

        private readonly StratifiedInlining si;
        private readonly Dictionary<string, Kind> kinds = new Dictionary<string, Kind>();
        private readonly Dictionary<StratifiedCallSite, Call> calls = new Dictionary<StratifiedCallSite, Call>();
        private readonly List<Kept> kept = new List<Kept>();
        private readonly int globals;
        private int depth;

        // set while the forward search runs
        public bool Active;

        // Set while FindLeastToVerify runs. A query there asks whether the tracked variables rule a path
        // out, and "no" only makes the caller track more variables. So a counterexample with a wrong value
        // gets its real values (and a call its expression, by the count) and the query is asked again,
        // until a call whose value was corrected is wrong again without any call getting its expression:
        // its arguments are not fixed by the tracked variables, and the answer is "no".
        public bool Refining;
        // whether the last answer was such a "no", which comes with no counterexample
        public bool Unsettled;

        // for the statistics line
        public int Calls, Facts, Rejected, Retries, RetriesFailed, Bodies, LeftUnsettled;
        public readonly System.Diagnostics.Stopwatch Time = new System.Diagnostics.Stopwatch();

        private ProverInterface prover { get { return si.prover; } }
        private VCExpressionGenerator gen { get { return si.prover.VCExprGen; } }

        public OutlinedValues(StratifiedInlining si, Program program)
        {
            this.si = si;
            globals = program.GlobalVariables.Count();
            var bodies = new HashSet<string>(program.Implementations.Select(i => i.Name));
            foreach (var impl in program.Implementations)
            {
                var kind = Recognise(impl, bodies);
                if (kind != null) kinds[impl.Name] = kind;
            }
        }

        // one line of statistics for the run that just ended, and a fresh count
        public void Report(string what)
        {
            Console.WriteLine(
                "Div/mod by value ({0}): {1} calls stood as functions, {2} counterexamples had a wrong value, {3} values added, {4} of {5} retries with the same arguments found none, {6} calls given their expression, {7:F1} s{8}",
                what, Calls, Rejected, Facts, RetriesFailed, Retries, Bodies, Time.Elapsed.TotalSeconds,
                LeftUnsettled > 0 ? string.Format(", {0} queries answered without settling the values", LeftUnsettled) : "");
            Calls = Rejected = Facts = Retries = RetriesFailed = Bodies = LeftUnsettled = 0;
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
            return new Kind
            {
                Params = impl.InParams.ToList(),
                Value = value,
                Fn = new Function(Token.NoToken, impl.Name + ".value", ins, res),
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
            if (kind.Size < 2) return null;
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

        // The answer to the query in the solver, a counterexample being one whose values are the real ones.
        public Outcome Check(ProverInterface.ErrorHandler reporter, StratifiedVC root)
        {
            var handler = new Handler(this, reporter, root);
            bool keeping = false; // the arguments of a path's first calls are asserted, one level up
            var corrected = new HashSet<Call>(); // Refining: the calls that were the first wrong one
            Unsettled = false;
            while (true)
            {
                handler.Path = null;
                var outcome = si.CheckOnce(handler);
                var path = handler.Path;
                if (keeping)
                {
                    si.PopScope();
                    keeping = false;
                    if (outcome == Outcome.Correct)
                    {
                        // no counterexample starts this way
                        RetriesFailed++;
                        continue;
                    }
                }
                if (outcome != Outcome.Errors || path == null) return outcome;

                Time.Start();
                Rejected++;
                foreach (var s in path)
                {
                    if (!s.Wrong || s.Real == null) continue;
                    Facts++;
                    Keep(gen.Eq(gen.Function(s.Call.Kind.Fn, s.Args.Select(Literal).ToList()), Literal(s.Real)), null);
                }
                // the first one: the arguments of the later ones come from its value
                int at = path.FindIndex(s => s.Wrong);
                var first = path[at];
                // step 2: every call with a wrong value counts this counterexample
                bool gave = false;
                foreach (var s in path)
                {
                    if (!s.Wrong || s.Call.Real) continue;
                    if (s.Real != null && ++s.Call.Wrong < s.Call.Kind.Size) continue;
                    GiveBody(s.Call);
                    gave = true;
                }
                if (Refining && !gave)
                {
                    Time.Stop();
                    if (corrected.Add(first.Call)) continue;
                    LeftUnsettled++;
                    Unsettled = true;
                    return Outcome.Errors;
                }
                if (!gave)
                {
                    // step 3
                    Retries++;
                    si.PushScope();
                    keeping = true;
                    for (int i = 0; i <= at; i++)
                    for (int j = 0; j < path[i].Args.Count; j++)
                    {
                        if (path[i].Args[j] != null)
                            prover.Assert(gen.Eq(path[i].Call.Args[j], Literal(path[i].Args[j])), true);
                    }
                }
                Time.Stop();
            }
        }

        private sealed class Handler : ProverInterface.ErrorHandler
        {
            private readonly OutlinedValues owner;
            private readonly ProverInterface.ErrorHandler inner;
            private readonly StratifiedVC root;

            // the calls on the path of a model with a wrong result; null if the model was passed on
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
