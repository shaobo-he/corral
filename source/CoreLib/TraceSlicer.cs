using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Linq;
using System.Numerics;
using System.Text;
using Microsoft.Boogie;
using VC;

namespace CoreLib
{
    // Path slicing for stratified inlining (/pathSlicing).
    //
    // The over-approximation query leaves the results of the calls that are not inlined ("open" calls)
    // unconstrained. Corral then inlines every open call on the counterexample. This pass decides which of
    // them the counterexample depends on; only those are inlined, and if there is none the counterexample is
    // reported as it stands.
    //
    // It walks the passive commands of the trace forwards and computes, for every variable, the set of open
    // calls its value may depend on. A conjunct "v == e" that is the first mention of v defines v, and v
    // depends on what e depends on. Every other conjunct is a condition of the path. An open call is needed
    // when
    //   - its callee may fail to return: ReturningProcedures does not accept it, or
    //   - a condition of the path depends on it.
    // The callee's preconditions need no test of their own. Under stratified inlining Boogie puts each one on
    // the caller's path at the call: a free precondition as an assume, which is a condition, and any other as
    // an assertion, on which the slicer gives up.
    // Every other open call can stay open. Replacing its unconstrained results by the results the callee
    // really computes changes only values that no condition reads, so the same path is an execution of the
    // program with those calls inlined.
    //
    // Only the path is read, never the values of the solver's model. An expression depends on every variable
    // it mentions, except where it reads a map. A read goes back through the writes the path made to the map,
    // also across the procedure instances the map passed through: a write to the same address gives the
    // value read, and a write to a different address is passed over; a write that may or may not be to the
    // same address adds its address, its value and the read's address. Where the map comes from anything
    // else (an input of the path, an open call), the read depends on that map and on the address. Two
    // addresses are the same when the path's definitions make them the same sum of values and a constant,
    // and different when only the constants differ (integer arithmetic). The effects of an open call are its
    // out-parameters and the globals of its modifies clause, as in the call's summary predicate.
    public sealed class TraceSlicer
    {
        private readonly StratifiedInlining si;
        private readonly HashSet<string> returning;

        // state of one run
        private Dictionary<StratifiedVC, List<Block>> trace;
        private Dictionary<StratifiedCallSite, int> sourceId;
        private List<GlobalVariable> globals;
        private ulong[] needed;
        private ulong[] mayNotReturn, byCondition, byQuantified; // why calls are needed, for the statistics
        private Dictionary<Variable, int> globalIndex;
        private int frames, fresh;
        private Dictionary<string, int> atoms; // opaque values, by their structure
        private Dictionary<Variable, int> varIds;

        // constants that the axioms fix to a number (SMACK places the globals this way)
        private readonly Dictionary<Constant, BigInteger> constValue;
        private readonly Dictionary<NAryExpr, Expr> expanded = new Dictionary<NAryExpr, Expr>(ReferenceEqualityComparer.Instance);
        private const int MaxDepth = 200, MaxSteps = 50000;

        // statistics over the life of this stratified-inlining instance
        public int Runs, OpenSeen, OpenDropped, Confirmed, GaveUp;
        public int KeptMayNotReturn, KeptCondition, KeptOnlyQuantified;
        public long Reads, ReadsByAddress, ReadsTooLong;
        public readonly Stopwatch Time = new Stopwatch();
        public readonly Dictionary<string, int> DroppedByCallee = new Dictionary<string, int>();
        public readonly Dictionary<string, int> GaveUpWhy = new Dictionary<string, int>();

        private static void Count(Dictionary<string, int> d, string key)
        {
            d[key] = d.TryGetValue(key, out var n) ? n + 1 : 1;
        }

        // marks the calls in t as needed
        private void Need(ulong[] t)
        {
            needed = TaintSet.Union(needed, t);
        }

        public TraceSlicer(StratifiedInlining si, Program program)
        {
            this.si = si;
            returning = ReturningProcedures.Compute(program);
            constValue = ConstantValues(program);
        }

        private Dictionary<Constant, BigInteger> ConstantValues(Program program)
        {
            var ret = new Dictionary<Constant, BigInteger>();
            var defs = new List<(Constant, Expr)>();
            foreach (var ax in program.Axioms)
            {
                if (ax.Expr is NAryExpr n && n.Fun is BinaryOperator op && op.Op == BinaryOperator.Opcode.Eq &&
                    n.Args[0] is IdentifierExpr id && id.Decl is Constant c && c.TypedIdent.Type.IsInt)
                    defs.Add((c, n.Args[1]));
            }
            for (var changed = true; changed;)
            {
                changed = false;
                foreach (var (c, e) in defs)
                {
                    if (!ret.ContainsKey(c) && TryValue(e, ret, 0, out var v))
                    {
                        ret[c] = v;
                        changed = true;
                    }
                }
            }
            return ret;
        }

        // the value of an expression of numbers and such constants
        private bool TryValue(Expr e, Dictionary<Constant, BigInteger> known, int depth, out BigInteger v)
        {
            v = BigInteger.Zero;
            if (depth > MaxDepth) return false;
            switch (e)
            {
                case LiteralExpr lit when lit.isBigNum:
                    v = lit.asBigNum.ToBigInteger;
                    return true;
                case IdentifierExpr id when id.Decl is Constant c:
                    return known.TryGetValue(c, out v);
                case NAryExpr n:
                    if (n.Fun is FunctionCall)
                        return Expand(n) is Expr body && TryValue(body, known, depth + 1, out v);
                    if (n.Fun is UnaryOperator u && u.Op == UnaryOperator.Opcode.Neg)
                    {
                        if (!TryValue(n.Args[0], known, depth + 1, out var x)) return false;
                        v = -x;
                        return true;
                    }
                    if (n.Fun is BinaryOperator b && n.Args.Count == 2 &&
                        TryValue(n.Args[0], known, depth + 1, out var l) && TryValue(n.Args[1], known, depth + 1, out var r))
                    {
                        switch (b.Op)
                        {
                            case BinaryOperator.Opcode.Add: v = l + r; return true;
                            case BinaryOperator.Opcode.Sub: v = l - r; return true;
                            case BinaryOperator.Opcode.Mul: v = l * r; return true;
                        }
                    }
                    return false;
                default:
                    return false;
            }
        }

        // A call to this procedure may be left open: the procedure can always return.
        public bool AlwaysReturns(string proc) => returning.Contains(proc);

        // Returns the open calls on the trace that have to be inlined; `open` lists all of them.
        public List<StratifiedCallSite> Slice(StratifiedVC main, Dictionary<StratifiedVC, List<Block>> traceBlocks,
            List<StratifiedCallSite> open)
        {
            Time.Start();
            Runs++;
            OpenSeen += open.Count;
            try
            {
                trace = traceBlocks;
                sourceId = new Dictionary<StratifiedCallSite, int>();
                for (int i = 0; i < open.Count; i++) sourceId[open[i]] = i;
                globals = si.program.GlobalVariables.ToList();
                globalIndex = new Dictionary<Variable, int>();
                for (int k = 0; k < globals.Count; k++) globalIndex[globals[k]] = k;
                needed = mayNotReturn = byCondition = byQuantified = null;
                frames = 0;
                fresh = 0;
                atoms = new Dictionary<string, int>();
                varIds = new Dictionary<Variable, int>();

                // quick exit: nothing can be left open when no open callee is known to return
                if (!open.Any(scs => returning.Contains(scs.callSite.calleeName)))
                    return open;

                Process(new Frame(main, frames++));

                var keep = new List<StratifiedCallSite>();
                for (int i = 0; i < open.Count; i++)
                {
                    if (TaintSet.Contains(needed, i))
                    {
                        keep.Add(open[i]);
                        if (TaintSet.Contains(mayNotReturn, i)) KeptMayNotReturn++;
                        else
                        {
                            KeptCondition++;
                            if (!TaintSet.Contains(byCondition, i)) KeptOnlyQuantified++;
                        }
                    }
                    else
                    {
                        OpenDropped++;
                        Count(DroppedByCallee, open[i].callSite.calleeName);
                    }
                }
                if (keep.Count == 0) Confirmed++;
                return keep;
            }
            catch (SliceGiveUp e)
            {
                GaveUp++;
                Count(GaveUpWhy, e.Message);
                return open;
            }
            finally
            {
                trace = null;
                sourceId = null;
                globals = null;
                globalIndex = null;
                atoms = null;
                varIds = null;
                Time.Stop();
            }
        }

        private sealed class SliceGiveUp : Exception
        {
            public SliceGiveUp(string why) : base(why) { }
        }

        // One procedure instance on the trace.
        private sealed class Frame
        {
            public readonly StratifiedVC Svc;
            public readonly int Id;
            public readonly Dictionary<Variable, ulong[]> Env = new Dictionary<Variable, ulong[]>();

            // for reads of maps: the definitions of this instance, and where the values of its inputs come
            // from (the caller's arguments; the outputs of the calls it inlines)
            public readonly Dictionary<Variable, Expr> Def = new Dictionary<Variable, Expr>();
            public readonly Dictionary<Variable, Arg> Bound = new Dictionary<Variable, Arg>();
            public Frame Caller;
            public IList<Expr> CallArgs;
            public Dictionary<Variable, int> InParamIndex;
            public readonly Dictionary<Variable, Form> Forms = new Dictionary<Variable, Form>();
            public readonly Dictionary<Expr, Form> ExprForms = new Dictionary<Expr, Form>(ReferenceEqualityComparer.Instance);

            public Frame(StratifiedVC svc, int id)
            {
                Svc = svc;
                Id = id;
            }
        }

        private void Process(Frame f)
        {
            if (!trace.TryGetValue(f.Svc, out var blocks)) throw new SliceGiveUp("no trace for " + f.Svc.info.Implementation.Name);
            var impl = f.Svc.info.Implementation;

            foreach (var block in blocks)
            {
                Dictionary<int, StratifiedCallSite> callAt = null;
                if (f.Svc.callSites.TryGetValue(block, out var sites))
                {
                    callAt = new Dictionary<int, StratifiedCallSite>();
                    foreach (var scs in sites) callAt[scs.callSite.numInstr] = scs;
                }

                for (int i = 0; i < block.Cmds.Count; i++)
                {
                    var assume = block.Cmds[i] as AssumeCmd;
                    if (assume == null)
                    {
                        // this VC mode has "assert true" and nothing else besides assumes
                        if (!(block.Cmds[i] is AssertCmd ac && ac.Expr is LiteralExpr lit && lit.IsTrue))
                            throw new SliceGiveUp("a command that is not an assume");
                        continue;
                    }

                    if (callAt != null && callAt.TryGetValue(i, out var site))
                    {
                        Call(f, site, (NAryExpr)assume.Expr);
                        continue;
                    }

                    if (assume.Expr is NAryExpr app && app.Fun is FunctionCall fc &&
                        fc.FunctionName.StartsWith(StratifiedVerificationConditionGeneratorBase.recordProcName) &&
                        !(fc.Func != null && (fc.Func.Body != null || fc.Func.DefinitionBody != null || fc.Func.DefinitionAxioms.Any())))
                    {
                        // values recorded for the trace; an uninterpreted predicate, never a constraint.
                        // They are read all the same (see Assume).
                        foreach (var a in app.Args) Dep(a, f);
                        continue;
                    }

                    bool exit = assume.Attributes.FindBoolAttribute("exitAssert");
                    Assume(f, assume.Expr, exit, impl);
                }
            }
        }

        // A conjunct "v == e" where v is a local that has not occurred yet defines v; it never restricts the
        // path. The exit assume does the same for the constants that carry a procedure's outputs. Any other
        // conjunct is a condition the path has to satisfy.
        //
        // "Has not occurred yet" is "has no entry in Env", so every earlier mention of a variable has to make
        // an entry, also where the mention is not a constraint: the arguments of a call that is not inlined
        // and recorded values. Otherwise "call r := f(v); assume v == r" would pass as a definition of v
        // although it asks f(v) == v.
        private void Assume(Frame f, Expr e, bool exit, Implementation impl)
        {
            if (e is NAryExpr n && n.Fun is BinaryOperator op)
            {
                if (op.Op == BinaryOperator.Opcode.And)
                {
                    Assume(f, n.Args[0], exit, impl);
                    Assume(f, n.Args[1], exit, impl);
                    return;
                }

                if ((op.Op == BinaryOperator.Opcode.Eq || op.Op == BinaryOperator.Opcode.Iff) &&
                    n.Args[0] is IdentifierExpr lhs && lhs.Decl != null && !f.Env.ContainsKey(lhs.Decl) &&
                    (lhs.Decl is LocalVariable || (exit && lhs.Decl is Constant && IsOutputConstant(lhs.Decl, impl))) &&
                    !Mentions(n.Args[1], lhs.Decl))
                {
                    f.Env[lhs.Decl] = Dep(n.Args[1], f);
                    f.Def[lhs.Decl] = n.Args[1];
                    return;
                }
            }

            // a condition of the path
            var t = Dep(e, f);
            Need(t);
            if (e is QuantifierExpr) byQuantified = TaintSet.Union(byQuantified, t);
            else byCondition = TaintSet.Union(byCondition, t);
        }

        private static bool IsOutputConstant(Variable v, Implementation impl)
        {
            return v.Name.StartsWith(impl.Name + "_");
        }

        // assume callee(globals before, in-parameters, out-parameters, modified globals after)
        private void Call(Frame f, StratifiedCallSite site, NAryExpr app)
        {
            var calleeImpl = si.implName2StratifiedInliningInfo[site.callSite.calleeName].Implementation;
            int nIn = globals.Count + calleeImpl.InParams.Count;
            var args = app.Args;

            if (si.attachedVC.TryGetValue(site, out var calleeVc))
            {
                var g = new Frame(calleeVc, frames++) { Caller = f, CallArgs = args, InParamIndex = InParamIndex(calleeImpl) };
                for (int k = 0; k < globals.Count; k++) g.Env[globals[k]] = Dep(args[k], f);
                for (int k = 0; k < calleeImpl.InParams.Count; k++)
                    g.Env[calleeImpl.InParams[k]] = Dep(args[globals.Count + k], f);

                Process(g);

                // outputs, in the order of the exit assume: out-parameters, then modified globals
                var outs = OutputConstants(calleeImpl);
                if (outs.Count != args.Count - nIn) throw new SliceGiveUp("outputs of " + calleeImpl.Name + ": " + outs.Count + " vs " + (args.Count - nIn));
                for (int k = nIn; k < args.Count; k++)
                {
                    var target = (args[k] as IdentifierExpr)?.Decl;
                    if (target == null) throw new SliceGiveUp("output argument is not a variable");
                    if (!g.Env.TryGetValue(outs[k - nIn], out var t)) throw new SliceGiveUp("exit of " + calleeImpl.Name + " not on the trace");
                    if (Output(f, target, t)) f.Bound[target] = new Arg(new IdentifierExpr(Token.NoToken, outs[k - nIn]), g);
                }
                return;
            }

            // an open call: its outputs are unconstrained in the model
            if (!sourceId.TryGetValue(site, out var id)) throw new SliceGiveUp("open call not listed: " + site.callSite.calleeName);
            var src = TaintSet.Of(id);
            for (int k = 0; k < nIn; k++) Dep(args[k], f); // the call reads them (see Assume)
            if (!returning.Contains(site.callSite.calleeName))
            {
                Need(src);
                mayNotReturn = TaintSet.Union(mayNotReturn, src);
            }
            for (int k = nIn; k < args.Count; k++)
            {
                var target = (args[k] as IdentifierExpr)?.Decl;
                if (target == null)
                {
                    Need(src);
                    byCondition = TaintSet.Union(byCondition, src);
                    continue;
                }
                Output(f, target, src);
            }
        }

        // A variable that receives an output of a call. It is new at the call; if it has occurred before, the
        // call's result is constrained by that earlier mention, which is then a condition. Returns whether
        // the variable is new.
        private bool Output(Frame f, Variable target, ulong[] t)
        {
            if (f.Env.TryGetValue(target, out var before))
            {
                var both = TaintSet.Union(before, t);
                Need(both);
                byCondition = TaintSet.Union(byCondition, both);
                return false;
            }
            f.Env[target] = t;
            return true;
        }

        private readonly Dictionary<Implementation, Dictionary<Variable, int>> inParamIndex =
            new Dictionary<Implementation, Dictionary<Variable, int>>();

        private Dictionary<Variable, int> InParamIndex(Implementation impl)
        {
            if (inParamIndex.TryGetValue(impl, out var cached)) return cached;
            var ret = new Dictionary<Variable, int>();
            for (int k = 0; k < impl.InParams.Count; k++) ret[impl.InParams[k]] = k;
            inParamIndex[impl] = ret;
            return ret;
        }

        private readonly Dictionary<Implementation, List<Variable>> outputConstants =
            new Dictionary<Implementation, List<Variable>>();

        private List<Variable> OutputConstants(Implementation impl)
        {
            if (outputConstants.TryGetValue(impl, out var cached)) return cached;
            var ret = new List<Variable>();
            foreach (var b in impl.Blocks)
            foreach (var c in b.Cmds)
            {
                if (c is AssumeCmd a && a.Attributes.FindBoolAttribute("exitAssert"))
                    CollectOutputs(a.Expr, ret);
            }
            outputConstants[impl] = ret;
            return ret;
        }

        private static void CollectOutputs(Expr e, List<Variable> ret)
        {
            if (e is NAryExpr n && n.Fun is BinaryOperator op)
            {
                if (op.Op == BinaryOperator.Opcode.And)
                {
                    CollectOutputs(n.Args[0], ret);
                    CollectOutputs(n.Args[1], ret);
                }
                else if ((op.Op == BinaryOperator.Opcode.Eq || op.Op == BinaryOperator.Opcode.Iff) &&
                         n.Args[0] is IdentifierExpr lhs && lhs.Decl is Constant)
                    ret.Add(lhs.Decl);
            }
        }

        // The open calls the value of e may depend on: those of every variable it mentions, except that a read
        // of a map is followed back through the writes to it (see Read).
        private ulong[] Dep(Expr e, Frame f, int depth = 0)
        {
            switch (e)
            {
                case LiteralExpr _:
                    return null;
                case IdentifierExpr id:
                    return Lookup(id.Decl, f);
                case NAryExpr n when depth < MaxDepth:
                    if (n.Fun is MapSelect sel && sel.Arity == 1 && n.Args.Count == 2)
                        return Read(n.Args[0], n.Args[1], f, depth + 1);
                    if (n.Fun is FunctionCall && Expand(n) is Expr body)
                        return Dep(body, f, depth + 1);
                    ulong[] t = null;
                    foreach (var a in n.Args) t = TaintSet.Union(t, Dep(a, f, depth + 1));
                    return t;
                default:
                    var c = new IdCollector();
                    c.VisitExpr(e);
                    if (c.HasCode) throw new SliceGiveUp("a code expression");
                    ulong[] u = null;
                    foreach (var v in c.Vars) u = TaintSet.Union(u, Lookup(v, f));
                    return u;
            }
        }

        // map[addr] in frame f
        private ulong[] Read(Expr map, Expr addr, Frame f, int depth)
        {
            Reads++;
            var addrDep = Dep(addr, f, depth);
            var a = FormOf(addr, f, depth);
            if (map is IdentifierExpr mentioned) Lookup(mentioned.Decl, f); // a mention (see Assume)
            ulong[] acc = null;
            var undecided = false;
            var mf = f;
            for (int steps = 0; steps < MaxSteps; steps++)
            {
                if (map is NAryExpr st && st.Fun is MapStore ms && ms.Arity == 1 && st.Args.Count == 3)
                {
                    var same = Same(a, FormOf(st.Args[1], mf, depth));
                    if (same == true)
                    {
                        if (!undecided) ReadsByAddress++;
                        return TaintSet.Union(TaintSet.Union(acc, Dep(st.Args[2], mf, depth)), undecided ? addrDep : null);
                    }
                    if (same == null)
                    {
                        acc = TaintSet.Union(acc, TaintSet.Union(Dep(st.Args[1], mf, depth), Dep(st.Args[2], mf, depth)));
                        undecided = true;
                    }
                    map = st.Args[0];
                    continue;
                }
                if (map is NAryExpr app && app.Fun is FunctionCall && Expand(app) is Expr body)
                {
                    map = body;
                    continue;
                }
                if (map is IdentifierExpr id && id.Decl != null && !(id.Decl is BoundVariable))
                {
                    var next = Resolve(id.Decl, mf);
                    if (next == null) return TaintSet.Union(TaintSet.Union(acc, Lookup(id.Decl, mf)), addrDep);
                    map = next.E;
                    mf = next.F;
                    continue;
                }
                return TaintSet.Union(TaintSet.Union(acc, Dep(map, mf, depth)), addrDep);
            }
            ReadsTooLong++;
            return TaintSet.Union(TaintSet.Union(acc, Dep(map, mf, depth)), addrDep);
        }

        // Where the value of v in frame f comes from: its definition on the path, the output of a call inlined
        // there, or for an input of the procedure, the argument of the call. Null if none of these.
        private Arg Resolve(Variable v, Frame f)
        {
            if (f.Def.TryGetValue(v, out var e)) return new Arg(e, f);
            if (f.Bound.TryGetValue(v, out var b)) return b;
            if (f.Caller != null)
            {
                if (v is GlobalVariable && globalIndex.TryGetValue(v, out var k)) return new Arg(f.CallArgs[k], f.Caller);
                if (f.InParamIndex.TryGetValue(v, out var j)) return new Arg(f.CallArgs[globals.Count + j], f.Caller);
            }
            return null;
        }

        // an expression of a frame
        private sealed class Arg
        {
            public readonly Expr E;
            public readonly Frame F;

            public Arg(Expr e, Frame f)
            {
                E = e;
                F = f;
            }
        }

        // the body of an {:inline} function applied to the arguments
        private Expr Expand(NAryExpr n)
        {
            if (!(n.Fun is FunctionCall fc) || fc.Func == null || fc.Func.Body == null) return null;
            if (expanded.TryGetValue(n, out var x)) return x;
            var fn = fc.Func;
            if (fn.TypeParameters.Count == 0 && fn.InParams.Count == n.Args.Count)
            {
                var map = new Dictionary<Variable, Expr>();
                for (int i = 0; i < n.Args.Count; i++) map[fn.InParams[i]] = n.Args[i];
                x = Substituter.Apply(Substituter.SubstitutionFromDictionary(map), fn.Body);
            }
            expanded[n] = x;
            return x;
        }

        // Whether two addresses are the same (true), different (false), or either (null).
        private static bool? Same(Form a, Form b)
        {
            if (a.Terms.Length != b.Terms.Length) return null;
            for (int i = 0; i < a.Terms.Length; i++)
            {
                if (a.Terms[i].Atom != b.Terms[i].Atom || a.Terms[i].Coef != b.Terms[i].Coef) return null;
            }
            return a.Const == b.Const;
        }

        // A number as a sum of opaque values with coefficients, sorted by atom, and a constant. An atom
        // stands for one value: a variable of one frame that the path does not define, or an operation other
        // than +, - and * by a constant, keyed by the operation and the forms of its arguments.
        private sealed class Form
        {
            public readonly (int Atom, BigInteger Coef)[] Terms;
            public readonly BigInteger Const;
            private string key;

            private static readonly (int, BigInteger)[] none = new (int, BigInteger)[0];

            private Form((int, BigInteger)[] terms, BigInteger c)
            {
                Terms = terms;
                Const = c;
            }

            public static Form Of(BigInteger c) => new Form(none, c);
            public static Form OfAtom(int atom) => new Form(new[] { (atom, BigInteger.One) }, BigInteger.Zero);
            public bool IsConst => Terms.Length == 0;
            public string Key => key ??= string.Join(",", Terms.Select(t => t.Atom + "*" + t.Coef)) + "+" + Const;

            public static Form Combine(Form x, Form y, int sign)
            {
                var d = new SortedDictionary<int, BigInteger>();
                foreach (var t in x.Terms) d[t.Atom] = t.Coef;
                foreach (var t in y.Terms) d[t.Atom] = (d.TryGetValue(t.Atom, out var c) ? c : BigInteger.Zero) + sign * t.Coef;
                return new Form(d.Where(kv => !kv.Value.IsZero).Select(kv => (kv.Key, kv.Value)).ToArray(), x.Const + sign * y.Const);
            }

            public Form Scale(BigInteger k)
            {
                if (k.IsZero) return Of(BigInteger.Zero);
                return new Form(Terms.Select(t => (t.Atom, t.Coef * k)).ToArray(), Const * k);
            }
        }

        private Form Fresh() => Form.OfAtom(--fresh);

        private int Intern(string key)
        {
            if (!atoms.TryGetValue(key, out var id)) atoms[key] = id = atoms.Count;
            return id;
        }

        private int VarId(Variable v)
        {
            if (!varIds.TryGetValue(v, out var id)) varIds[v] = id = varIds.Count;
            return id;
        }

        // the value of e in frame f as a Form
        private Form FormOf(Expr e, Frame f, int depth)
        {
            if (depth > MaxDepth) return Fresh();
            switch (e)
            {
                case LiteralExpr lit:
                    return lit.isBigNum ? Form.Of(lit.asBigNum.ToBigInteger) : Form.OfAtom(Intern("l" + lit));
                case IdentifierExpr id:
                    return id.Decl == null || id.Decl is BoundVariable ? Fresh() : FormOfVar(id.Decl, f, depth + 1);
                case NAryExpr n:
                    if (f.ExprForms.TryGetValue(n, out var cached)) return cached;
                    var r = FormOfApp(n, f, depth + 1);
                    f.ExprForms[n] = r;
                    return r;
                default:
                    return Fresh();
            }
        }

        private Form FormOfVar(Variable v, Frame f, int depth)
        {
            if (f.Forms.TryGetValue(v, out var cached)) return cached;
            Form r;
            var next = Resolve(v, f);
            if (next != null) r = FormOf(next.E, next.F, depth);
            else if (v is Constant c && constValue.TryGetValue(c, out var value)) r = Form.Of(value);
            else r = Form.OfAtom(Intern("v" + f.Id + "." + VarId(v)));
            f.Forms[v] = r;
            return r;
        }

        private Form FormOfApp(NAryExpr n, Frame f, int depth)
        {
            if (n.Fun is FunctionCall && Expand(n) is Expr body) return FormOf(body, f, depth);
            if (n.Fun is BinaryOperator b && n.Args.Count == 2)
            {
                switch (b.Op)
                {
                    case BinaryOperator.Opcode.Add:
                        return Form.Combine(FormOf(n.Args[0], f, depth), FormOf(n.Args[1], f, depth), 1);
                    case BinaryOperator.Opcode.Sub:
                        return Form.Combine(FormOf(n.Args[0], f, depth), FormOf(n.Args[1], f, depth), -1);
                    case BinaryOperator.Opcode.Mul:
                        var x = FormOf(n.Args[0], f, depth);
                        var y = FormOf(n.Args[1], f, depth);
                        if (x.IsConst) return y.Scale(x.Const);
                        if (y.IsConst) return x.Scale(y.Const);
                        return Form.OfAtom(Intern("*(" + x.Key + ";" + y.Key + ")"));
                }
            }
            if (n.Fun is UnaryOperator u && u.Op == UnaryOperator.Opcode.Neg) return FormOf(n.Args[0], f, depth).Scale(-1);
            if (n.Fun is MapSelect sel && sel.Arity == 1 && n.Args.Count == 2)
            {
                var m = MapKey(n.Args[0], f);
                return m == null ? Fresh() : Form.OfAtom(Intern("[" + m + "](" + FormOf(n.Args[1], f, depth).Key + ")"));
            }
            // any other operation gives equal values for equal arguments (maps by the variable that holds them)
            if (n.Type == null) return Fresh();
            var sb = new StringBuilder(n.Fun.FunctionName).Append(':').Append(n.Type).Append('(');
            foreach (var arg in n.Args)
            {
                if (arg.Type == null) return Fresh();
                if (arg.Type.IsMap)
                {
                    var m = MapKey(arg, f);
                    if (m == null) return Fresh();
                    sb.Append(m);
                }
                else sb.Append(FormOf(arg, f, depth).Key);
                sb.Append(';');
            }
            return Form.OfAtom(Intern(sb.Append(')').ToString()));
        }

        // The variable a map value is held in, after copies, or null.
        private string MapKey(Expr map, Frame f)
        {
            for (int i = 0; i < MaxDepth; i++)
            {
                if (!(map is IdentifierExpr id) || id.Decl == null || id.Decl is BoundVariable) return null;
                var next = Resolve(id.Decl, f);
                if (next == null || !(next.E is IdentifierExpr)) return "m" + f.Id + "." + VarId(id.Decl);
                map = next.E;
                f = next.F;
            }
            return null;
        }

        private static ulong[] Lookup(Variable v, Frame f)
        {
            if (v == null || v is BoundVariable) return null;
            if (f.Env.TryGetValue(v, out var t)) return t;
            f.Env[v] = null; // an input of the path: a parameter of main, a havocked value, a constant
            return null;
        }

        private sealed class IdCollector : ReadOnlyVisitor
        {
            public readonly List<Variable> Vars = new List<Variable>();
            public bool BoundToo;
            public bool HasCode;

            public override Expr VisitIdentifierExpr(IdentifierExpr node)
            {
                if (node.Decl != null && (BoundToo || !(node.Decl is BoundVariable))) Vars.Add(node.Decl);
                return base.VisitIdentifierExpr(node);
            }

            // its local variables are not values of the path
            public override Expr VisitCodeExpr(CodeExpr node)
            {
                HasCode = true;
                return node;
            }
        }

        private static bool Mentions(Expr e, Variable v)
        {
            var c = new IdCollector { BoundToo = true };
            c.VisitExpr(e);
            return c.Vars.Contains(v) || c.HasCode;
        }
    }

    // Sets of open calls as immutable bit sets; null is the empty set.
    internal static class TaintSet
    {
        public static ulong[] Of(int id)
        {
            var r = new ulong[id / 64 + 1];
            r[id / 64] = 1UL << (id % 64);
            return r;
        }

        public static bool Contains(ulong[] t, int id)
        {
            return t != null && id / 64 < t.Length && (t[id / 64] & (1UL << (id % 64))) != 0;
        }

        public static ulong[] Union(ulong[] a, ulong[] b)
        {
            if (a == null || ReferenceEquals(a, b)) return b;
            if (b == null) return a;
            bool bInA = true, aInB = true;
            int n = Math.Max(a.Length, b.Length);
            for (int i = 0; i < n; i++)
            {
                ulong x = i < a.Length ? a[i] : 0, y = i < b.Length ? b[i] : 0;
                if ((y & ~x) != 0) bInA = false;
                if ((x & ~y) != 0) aInB = false;
            }
            if (bInA) return a;
            if (aInB) return b;
            var r = new ulong[n];
            for (int i = 0; i < n; i++) r[i] = (i < a.Length ? a[i] : 0) | (i < b.Length ? b[i] : 0);
            return r;
        }
    }

    // Procedures that have a returning execution from every state that satisfies their preconditions.
    // Leaving a call to one of them open cannot hide a path that the callee would have blocked.
    //
    // A procedure is accepted when no path in it can stop an execution: its blocks are made of assignments,
    // havocs and calls to accepted procedures, and every branch has a way out for every case (a successor
    // without a condition, or one that starts with "assume c" next to one that starts with "assume !c").
    // Rejected: any other assume, recursion (so also the procedures that loop extraction makes), loops,
    // postconditions, and where clauses, which Boogie turns into assumes: those of the procedure's
    // parameters and locals (assumed in its body), of the out-parameters of the procedures it calls (assumed
    // at the call), and of any global (assumed at the entry of every implementation; then nothing is
    // accepted).
    //
    // Preconditions are not checked here: at a call left open they are on the caller's path (see TraceSlicer).
    // Inside an accepted procedure, a call is accepted only if the callee's preconditions are preconditions of
    // the procedure itself.
    internal static class ReturningProcedures
    {
        public static HashSet<string> Compute(Program program)
        {
            if (program.GlobalVariables.Any(g => g.TypedIdent.WhereExpr != null)) return new HashSet<string>();
            // A call with a wildcard argument assumes the callee's preconditions about some value, not about
            // the argument the callee receives.
            var wildcardCallees = new HashSet<string>(program.Implementations.SelectMany(i => i.Blocks)
                .SelectMany(b => b.Cmds.OfType<CallCmd>()).Where(c => c.Ins.Any(x => x == null)).Select(c => c.callee));

            var impls = new Dictionary<string, Implementation>();
            foreach (var impl in program.Implementations) impls[impl.Name] = impl;
            var functions = new HashSet<string>(program.Functions.Select(f => f.Name));
            var memo = new Dictionary<string, bool>();
            var visiting = new HashSet<string>();

            bool Returns(string name)
            {
                if (memo.TryGetValue(name, out var known)) return known;
                if (!impls.TryGetValue(name, out var impl) || wildcardCallees.Contains(name)) return false;
                if (!visiting.Add(name)) return false; // recursion
                var ok = Check(impl);
                visiting.Remove(name);
                memo[name] = ok;
                return ok;
            }

            bool Check(Implementation impl)
            {
                if (impl.Proc.Ensures.Any(e => !EnsuresOk(e, impl.Proc, true))) return false;
                // the where clauses of parameters are on the procedure's formals, not on the implementation's
                if (impl.Proc.InParams.Concat(impl.Proc.OutParams).Concat(impl.InParams).Concat(impl.OutParams)
                        .Concat(impl.LocVars).Any(v => v.TypedIdent.WhereExpr != null))
                    return false;
                if (!Acyclic(impl)) return false;

                // the condition a block starts with, if any; no other command may stop an execution
                var guard = new Dictionary<Block, Expr>();
                foreach (var b in impl.Blocks)
                {
                    bool leading = true;
                    Expr g = null;
                    foreach (var c in b.Cmds)
                    {
                        if (c is AssumeCmd a)
                        {
                            if (IsTrue(a.Expr)) continue;
                            if (leading && g == null)
                            {
                                g = a.Expr;
                                continue;
                            }
                            return false;
                        }
                        leading = false;
                        if (!CmdOk(c, impl)) return false;
                    }
                    guard[b] = g;
                }

                if (guard[impl.Blocks[0]] != null) return false;
                foreach (var b in impl.Blocks)
                {
                    if (b.TransferCmd is ReturnCmd) continue;
                    if (!(b.TransferCmd is GotoCmd gc) || gc.LabelTargets.Count == 0) return false;
                    var gs = gc.LabelTargets.Select(t => guard[t]).ToList();
                    if (gs.Any(g => g == null)) continue;
                    if (!Complementary(gs)) return false;
                }
                return true;
            }

            bool CmdOk(Cmd c, Implementation caller)
            {
                switch (c)
                {
                    case AssignCmd _:
                        return true;
                    case HavocCmd h:
                        return h.Vars.All(v => v.Decl != null && v.Decl.TypedIdent.WhereExpr == null);
                    case AssertCmd a:
                        return IsTrue(a.Expr);
                    case CallCmd cc:
                        if (cc.Proc == null || cc.IsAsync) return false;
                        if (IsRecord(cc.Proc, impls.ContainsKey(cc.Proc.Name), functions))
                            return true; // records a value for the trace
                        if (!PreconditionsCarryOver(cc.Proc, caller.Proc)) return false;
                        if (cc.Proc.OutParams.Any(v => v.TypedIdent.WhereExpr != null)) return false; // assumed at the call
                        return impls.ContainsKey(cc.Proc.Name)
                            ? Returns(cc.Proc.Name)
                            : cc.Proc.Ensures.All(e => EnsuresOk(e, cc.Proc, false));
                    default:
                        return false;
                }
            }

            foreach (var name in impls.Keys.ToList()) Returns(name);
            return new HashSet<string>(memo.Where(kv => kv.Value).Select(kv => kv.Key));
        }

        public static List<Expr> Preconditions(Procedure proc)
        {
            return proc.Requires.Select(r => r.Condition).Where(e => !IsTrue(e)).ToList();
        }

        private static bool IsTrue(Expr e)
        {
            return e is LiteralExpr l && l.IsTrue;
        }

        // A procedure that only records a value for the trace: it has the name Corral looks for and nothing
        // that changes or restricts the state. One with a body, a result, a modifies clause or a condition
        // is a procedure like any other. `functions` are the names of the functions the program declares.
        private static bool IsRecord(Procedure proc, bool hasBody, HashSet<string> functions)
        {
            return proc.Name.StartsWith(StratifiedVerificationConditionGeneratorBase.recordProcName) && !hasBody &&
                   proc.OutParams.Count == 0 && proc.Modifies.Count == 0 && Preconditions(proc).Count == 0 &&
                   proc.Ensures.All(e => IsTrue(e.Condition) || IsRecordedValue(e, proc, functions)) &&
                   proc.InParams.All(v => v.TypedIdent.WhereExpr == null);
        }

        // The postcondition stratified inlining adds to a record procedure is not a constraint: the
        // application of a function it makes for the purpose, named after the procedure. A function of that
        // name that the program declares is another one.
        private static bool IsRecordedValue(Ensures e, Procedure proc, HashSet<string> functions)
        {
            return e.Free && e.Condition is NAryExpr n && n.Fun is FunctionCall fc && fc.FunctionName == proc.Name &&
                   !functions.Contains(proc.Name);
        }

        // The postcondition stratified inlining adds to every procedure with a body is not a constraint: the
        // application of the procedure's summary predicate, named after the procedure.
        private static bool EnsuresOk(Ensures e, Procedure proc, bool hasBody)
        {
            if (IsTrue(e.Condition)) return true;
            return hasBody && e.Free && e.Attributes.FindBoolAttribute("si_fcall") &&
                   e.Condition is NAryExpr n && n.Fun is FunctionCall fc && fc.FunctionName == proc.Name;
        }

        // A call inside an accepted procedure is accepted when each precondition of the callee is a
        // precondition of the caller over globals the caller never changes. Both have to mention globals only:
        // then equal text means the same expression (a formal of the caller can have a global's name).
        private static bool PreconditionsCarryOver(Procedure callee, Procedure caller)
        {
            var conditions = Preconditions(callee);
            if (conditions.Count == 0) return true;
            var have = new HashSet<string>(Preconditions(caller).Where(OverGlobals).Select(e => e.ToString()));
            var modified = new HashSet<Variable>(caller.Modifies.Select(m => m.Decl));
            foreach (var cond in conditions)
            {
                if (!OverGlobals(cond) || !have.Contains(cond.ToString())) return false;
                var vars = new VariableCollector();
                vars.VisitExpr(cond);
                if (vars.usedVars.Any(v => modified.Contains(v))) return false;
            }
            return true;
        }

        private static bool OverGlobals(Expr e)
        {
            var vars = new VariableCollector();
            vars.VisitExpr(e);
            return vars.usedVars.All(v => v is GlobalVariable);
        }

        private static bool Complementary(List<Expr> guards)
        {
            var texts = new HashSet<string>(guards.Select(g => g.ToString()));
            foreach (var g in guards)
            {
                if (g is NAryExpr n && n.Fun is UnaryOperator u && u.Op == UnaryOperator.Opcode.Not &&
                    texts.Contains(n.Args[0].ToString()))
                    return true;
            }
            return false;
        }

        private static bool Acyclic(Implementation impl)
        {
            var state = new Dictionary<Block, int>(); // 1: on the stack, 2: done
            var stack = new Stack<(Block, int)>();
            stack.Push((impl.Blocks[0], 0));
            state[impl.Blocks[0]] = 1;
            while (stack.Count > 0)
            {
                var (b, next) = stack.Pop();
                var targets = (b.TransferCmd as GotoCmd)?.LabelTargets;
                if (targets == null || next >= targets.Count)
                {
                    state[b] = 2;
                    continue;
                }
                stack.Push((b, next + 1));
                var t = targets[next];
                if (state.TryGetValue(t, out var st))
                {
                    if (st == 1) return false;
                    continue;
                }
                state[t] = 1;
                stack.Push((t, 0));
            }
            return true;
        }
    }
}
