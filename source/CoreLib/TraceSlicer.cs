using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Diagnostics;
using System.Linq;
using System.Numerics;
using Microsoft.Boogie;
using Microsoft.Boogie.VCExprAST;
using VC;

namespace CoreLib
{
    // Path slicing for stratified inlining (/pathSlicing).
    //
    // The over-approximation query leaves the results of the calls that are not inlined ("open" calls)
    // unconstrained. Corral then inlines every open call on the counterexample. This pass decides which of
    // them the counterexample actually depends on; only those are inlined, and if there is none the
    // counterexample is reported as it stands.
    //
    // It walks the trace forwards over the passive commands and computes, for every value, the set of open
    // calls it may depend on (called its taint below). An open call is needed when
    //   - its callee may fail to return (ReturningProcedures decides that), or
    //   - a condition assumed on the trace depends on it, or
    //   - the address of a memory write depends on it.
    // Every other open call can stay open: replacing its unconstrained results by the results the callee
    // really computes changes only values that no condition and no write address on the trace reads, so the
    // same path is an execution of the program with those calls inlined.
    //
    // Memory is tracked per cell. The cell an access touches is read from the solver's model; this is
    // sound because write addresses do not depend on the calls left open (third rule above), so they are
    // the same in the repaired execution, and a read whose address depends on such a call depends on it
    // itself. Anything the pass does not understand (quantifiers, lambdas, a model value it cannot get) is
    // treated as depending on everything it mentions.
    //
    // The effects of an open call are its out-parameters and the globals of its modifies clause, as in the
    // call's summary predicate.
    public sealed class TraceSlicer
    {
        private readonly StratifiedInlining si;
        private readonly Dictionary<string, List<Expr>> returning; // with their preconditions
        private readonly Dictionary<Function, int> funcKind = new Dictionary<Function, int>();
        private readonly SubstitutingVCExprVisitor substVisitor;

        // state of one run
        private Dictionary<StratifiedVC, List<Block>> trace;
        private Dictionary<StratifiedCallSite, int> sourceId;
        private ulong[] needed;

        // statistics over the life of this stratified-inlining instance
        public int Runs, OpenSeen, OpenDropped, Confirmed, ModelQueries, ModelFailures, GaveUp;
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
            substVisitor = new SubstitutingVCExprVisitor(si.prover.VCExprGen);
        }

        // A call to this procedure may be left open: the procedure can always return.
        public bool AlwaysReturns(string proc) => returning.ContainsKey(proc);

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
                needed = null;

                // quick exit: nothing can be left open when no open callee is known to return
                if (!open.Any(scs => returning.ContainsKey(scs.callSite.calleeName)))
                    return open;

                Process(new Frame(main, null));

                var keep = new List<StratifiedCallSite>();
                for (int i = 0; i < open.Count; i++)
                {
                    if (TaintSet.Contains(needed, i))
                    {
                        keep.Add(open[i]);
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
                Time.Stop();
            }
        }

        private sealed class SliceGiveUp : Exception
        {
            public SliceGiveUp(string why) : base(why) { }
        }

        #region Frames

        // One procedure instance on the trace.
        private sealed class Frame
        {
            public readonly StratifiedVC Svc;
            public readonly StratifiedCallSite Via; // call site it is attached to; null for main
            public readonly Dictionary<Variable, object> Env = new Dictionary<Variable, object>();
            public VCExprSubstitution Subst;
            public HashSet<VCExprVar> Unmapped;
            public Dictionary<string, string> ModelCache;
            public Dictionary<Variable, List<Pointwise>> Pending; // maps being defined cell by cell

            public Frame(StratifiedVC svc, StratifiedCallSite via)
            {
                Svc = svc;
                Via = via;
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

                    // the variable of a call site: a control variable of the encoding, not a program value
                    if (assume.Attributes.FindBoolAttribute(StratifiedVerificationConditionGeneratorBase.callSiteVarAttr))
                        continue;

                    if (assume.Expr is NAryExpr app && app.Fun is FunctionCall fc &&
                        fc.FunctionName.StartsWith(StratifiedVerificationConditionGeneratorBase.recordProcName))
                    {
                        // values recorded for the trace; an uninterpreted predicate, never a constraint.
                        // They are read all the same (see Assume).
                        foreach (var a in app.Args) Any(a, f);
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
        // an entry, also where the mention is not a constraint: the arguments of a call that is not inlined,
        // recorded values, and the variables of a map definition that is still being collected. Otherwise
        // "call r := f(v); assume v == r" would pass as a definition of v although it asks f(v) == v.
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
                    (f.Pending == null || !f.Pending.ContainsKey(lhs.Decl)) &&
                    (lhs.Decl is LocalVariable || (exit && lhs.Decl is Constant && IsOutputConstant(lhs.Decl, impl))) &&
                    !Mentions(n.Args[1], lhs.Decl))
                {
                    f.Env[lhs.Decl] = IsMap(lhs.Decl) ? (object)Map(n.Args[1], f) : Value(n.Args[1], f);
                    return;
                }
            }

            if (TryPointwise(f, e)) return;
            Need(Value(e, f)); // a condition of the path
        }

        #region Maps defined cell by cell

        // "forall x :: G(x) ==> M[x] == E(x)" for a map M that nothing has constrained yet does not restrict
        // the path: it says what M holds where G is true. SMACK's memset and memcpy are written this way.
        // Several such statements about one map are collected until the map is first read. They restrict the
        // path only if two of them cover the same cell, so that case is checked: for the cells that hold a
        // tainted value the model says which statements apply, and for all other cells the statements must
        // be untainted unless there is just one.
        private sealed class Pointwise
        {
            public int Group; // the branches of one if-then-else never cover the same cell
            public Variable X;
            public List<(Expr, bool)> Guards; // each with the truth value it must have
            public Expr Value;
        }

        private bool TryPointwise(Frame f, Expr e)
        {
            if (!(e is ForallExpr q) || q.Dummies.Count != 1 || q.TypeParameters.Count != 0) return false;
            var x = q.Dummies[0];
            var body = q.Body;
            var guards = new List<(Expr, bool)>();
            if (body is NAryExpr imp && imp.Fun is BinaryOperator io && io.Op == BinaryOperator.Opcode.Imp)
            {
                guards.Add((imp.Args[0], true));
                body = imp.Args[1];
            }
            if (!(body is NAryExpr eq) || !(eq.Fun is BinaryOperator eo) ||
                (eo.Op != BinaryOperator.Opcode.Eq && eo.Op != BinaryOperator.Opcode.Iff))
                return false;
            if (!(eq.Args[0] is NAryExpr sel) || !(sel.Fun is MapSelect) || sel.Args.Count != 2) return false;
            if (!(sel.Args[0] is IdentifierExpr mv) || !(sel.Args[1] is IdentifierExpr ix) || ix.Decl != x) return false;
            var m = mv.Decl;
            if (m == null || !(m is LocalVariable || m is Formal) || f.Env.ContainsKey(m)) return false;
            if (Mentions(eq.Args[1], m) || guards.Any(g => Mentions(g.Item1, m))) return false;

            // everything the statement mentions has occurred from here on (see Assume); a map among them
            // that is itself still being collected is complete now
            var mentioned = new IdCollector();
            foreach (var g in guards) mentioned.VisitExpr(g.Item1);
            mentioned.VisitExpr(eq.Args[1]);
            foreach (var v in mentioned.Vars) Lookup(v, f);
            if (f.Env.ContainsKey(m)) return false;

            if (f.Pending == null) f.Pending = new Dictionary<Variable, List<Pointwise>>();
            if (!f.Pending.TryGetValue(m, out var list)) f.Pending[m] = list = new List<Pointwise>();
            Split(list, list.Count == 0 ? 0 : list[list.Count - 1].Group + 1, x, guards, eq.Args[1], 0);
            return true;
        }

        private static void Split(List<Pointwise> list, int group, Variable x, List<(Expr, bool)> guards, Expr value,
            int depth)
        {
            if (depth < 4 && value is NAryExpr n && n.Fun is IfThenElse)
            {
                Split(list, group, x, new List<(Expr, bool)>(guards) { (n.Args[0], true) }, n.Args[1], depth + 1);
                Split(list, group, x, new List<(Expr, bool)>(guards) { (n.Args[0], false) }, n.Args[2], depth + 1);
                return;
            }
            list.Add(new Pointwise { Group = group, X = x, Guards = guards, Value = value });
        }

        private static Expr At(Expr e, Variable x, BigInteger a)
        {
            var value = new Dictionary<Variable, Expr>
                { [x] = Expr.Literal(Microsoft.BaseTypes.BigNum.FromBigInt(a)) };
            return Substituter.Apply(Substituter.SubstitutionFromDictionary(value), e);
        }

        // E is M[x] or M[c + x] for a map M and an offset c that do not mention x
        private bool ReadOf(Expr e, Variable x, out Expr map, out Expr offset)
        {
            map = null;
            offset = null;
            if (!(e is NAryExpr n) || n.Args.Count != 2) return false;
            if (!(n.Fun is MapSelect) && !(n.Fun is FunctionCall fc && fc.Func != null && Kind(fc.Func) == 1)) return false;
            if (Mentions(n.Args[0], x)) return false;
            map = n.Args[0];
            var index = n.Args[1];
            if (index is IdentifierExpr id && id.Decl == x) return true;
            if (!(index is NAryExpr sum) || sum.Args.Count != 2 || !IsPlus(sum.Fun)) return false;
            for (int k = 0; k < 2; k++)
            {
                if (sum.Args[k] is IdentifierExpr v && v.Decl == x && !Mentions(sum.Args[1 - k], x))
                {
                    offset = sum.Args[1 - k];
                    return true;
                }
            }
            return false;
        }

        private static bool IsPlus(IAppliable fun)
        {
            if (fun is BinaryOperator op) return op.Op == BinaryOperator.Opcode.Add;
            if (!(fun is FunctionCall fc) || fc.Func?.Body == null || fc.Func.InParams.Count != 2) return false;
            return fc.Func.Body is NAryExpr b && b.Fun is BinaryOperator bo && bo.Op == BinaryOperator.Opcode.Add &&
                   b.Args[0] is IdentifierExpr p0 && p0.Decl == fc.Func.InParams[0] &&
                   b.Args[1] is IdentifierExpr p1 && p1.Decl == fc.Func.InParams[1];
        }

        // true unless the model says that one of the guards fails at address a
        private bool Applies(Pointwise p, BigInteger a, Frame f)
        {
            foreach (var (g, wanted) in p.Guards)
            {
                if (!ModelString(At(g, p.X, a), f, out var v)) continue;
                if (string.Equals(v, "true", StringComparison.OrdinalIgnoreCase) != wanted) return false;
            }
            return true;
        }

        private MapTaint Finish(Frame f, Variable m)
        {
            var list = f.Pending[m];
            f.Pending.Remove(m);

            ulong[] guardTaint = null;
            foreach (var p in list)
            foreach (var (g, _) in p.Guards)
                guardTaint = TaintSet.Union(guardTaint, FreeVariables(g, f));

            // per statement: the taint of the value outside the cells looked at one by one, and those cells
            var rests = new ulong[list.Count][];
            var exact = new bool[list.Count];
            var cells = new HashSet<BigInteger>();
            ulong[] everything = guardTaint;
            for (int i = 0; i < list.Count; i++)
            {
                var p = list[i];
                if (!Mentions(p.Value, p.X))
                {
                    rests[i] = Any(p.Value, f);
                }
                else if (ReadOf(p.Value, p.X, out var mapExpr, out var offset))
                {
                    var src = Map(mapExpr, f);
                    var offsetTaint = offset == null ? null : Value(offset, f);
                    var shift = BigInteger.Zero;
                    if (offsetTaint == null && (offset == null || ModelValue(offset, f, out shift)))
                    {
                        exact[i] = true;
                        rests[i] = src.Rest;
                        foreach (var cell in src.Cells) cells.Add(cell - shift);
                    }
                    else
                        rests[i] = TaintSet.Union(src.Any, offsetTaint);
                    everything = TaintSet.Union(everything, src.Any);
                }
                else
                    rests[i] = FreeVariables(p.Value, f);
                everything = TaintSet.Union(everything, rests[i]);
            }

            if (guardTaint != null)
            {
                // which cells are written depends on a dropped call
                Need(guardTaint);
                return MapTaint.All(everything);
            }

            ulong[] rest = null;
            foreach (var r in rests) rest = TaintSet.Union(rest, r);
            bool several = list.Select(p => p.Group).Distinct().Count() > 1;
            if (several) Need(rest);

            var result = MapTaint.All(rest);
            foreach (var a in cells)
            {
                ulong[] t = null;
                int first = -1;
                bool overlap = false;
                for (int i = 0; i < list.Count; i++)
                {
                    if (!Applies(list[i], a, f)) continue;
                    if (first < 0) first = list[i].Group;
                    else if (list[i].Group != first) overlap = true;
                    t = TaintSet.Union(t, exact[i] ? Any(At(list[i].Value, list[i].X, a), f) : rests[i]);
                }
                if (overlap) Need(t);
                result = result.Set(a, t);
            }
            return result;
        }

        #endregion

        private static bool IsOutputConstant(Variable v, Implementation impl)
        {
            return v.Name.StartsWith(impl.Name + "_");
        }

        // assume callee(globals before, in-parameters, out-parameters, modified globals after)
        private void Call(Frame f, StratifiedCallSite site, NAryExpr app)
        {
            var calleeInfo = si.implName2StratifiedInliningInfo[site.callSite.calleeName];
            var calleeImpl = calleeInfo.Implementation;
            var globals = si.program.GlobalVariables.ToList();
            int nIn = globals.Count + calleeImpl.InParams.Count;
            var args = app.Args;

            if (si.attachedVC.TryGetValue(site, out var calleeVc))
            {
                var g = new Frame(calleeVc, site);
                for (int k = 0; k < globals.Count; k++) g.Env[globals[k]] = Abstract(args[k], f);
                for (int k = 0; k < calleeImpl.InParams.Count; k++)
                    g.Env[calleeImpl.InParams[k]] = Abstract(args[globals.Count + k], f);

                Process(g);

                // outputs, in the order of the exit assume: out-parameters, then modified globals
                var outs = OutputConstants(g, calleeImpl);
                if (outs.Count != args.Count - nIn) throw new SliceGiveUp("outputs of " + calleeImpl.Name + ": " + outs.Count + " vs " + (args.Count - nIn));
                for (int k = nIn; k < args.Count; k++)
                {
                    var target = (args[k] as IdentifierExpr)?.Decl;
                    if (target == null) throw new SliceGiveUp("output argument is not a variable");
                    int o = k - nIn;
                    if (!g.Env.TryGetValue(outs[o], out var val)) throw new SliceGiveUp("exit of " + calleeImpl.Name + " not on the trace");
                    f.Env[target] = IsMap(target) ? (val as MapTaint ?? MapTaint.Clean) : (val as ulong[]);
                }
                return;
            }

            // an open call: its outputs are unconstrained in the model
            if (!sourceId.TryGetValue(site, out var id)) throw new SliceGiveUp("open call not listed: " + site.callSite.calleeName);
            var src = TaintSet.Of(id);
            for (int k = 0; k < nIn; k++) Abstract(args[k], f); // the call reads them (see Assume)
            if (!ReturnsHere(f, site, calleeImpl.Proc, globals, args)) Need(src);
            for (int k = nIn; k < args.Count; k++)
            {
                var target = (args[k] as IdentifierExpr)?.Decl;
                if (target == null)
                {
                    Need(src);
                    continue;
                }
                f.Env[target] = IsMap(target) ? (object)MapTaint.All(src) : src;
            }
        }

        // The callee has a returning execution from the state at this call: it is one of the accepted
        // procedures and each of its preconditions holds here whatever the dropped calls return.
        private bool ReturnsHere(Frame f, StratifiedCallSite site, Procedure callee, List<GlobalVariable> globals,
            IList<Expr> args)
        {
            if (!returning.TryGetValue(site.callSite.calleeName, out var conditions)) return false;
            if (conditions.Count == 0) return true;
            var actual = new Dictionary<Variable, Expr>();
            for (int k = 0; k < globals.Count; k++) actual[globals[k]] = args[k];
            for (int k = 0; k < callee.InParams.Count; k++) actual[callee.InParams[k]] = args[globals.Count + k];
            var subst = Substituter.SubstitutionFromDictionary(actual);
            foreach (var cond in conditions)
            {
                var here = Substituter.Apply(subst, cond);
                if (Value(here, f) != null) return false;
                if (!ModelString(here, f, out var v) || !string.Equals(v, "true", StringComparison.OrdinalIgnoreCase))
                    return false;
            }
            return true;
        }

        private readonly Dictionary<Implementation, List<Variable>> outputConstants =
            new Dictionary<Implementation, List<Variable>>();

        private List<Variable> OutputConstants(Frame g, Implementation impl)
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

        #endregion

        #region Abstract evaluation

        private static bool IsMap(Variable v)
        {
            return v.TypedIdent.Type.IsMap;
        }

        private static bool IsMap(Expr e)
        {
            switch (e)
            {
                case IdentifierExpr id:
                    return id.Decl != null && IsMap(id.Decl);
                case OldExpr o:
                    return IsMap(o.Expr);
                case LambdaExpr _:
                    return true;
                case NAryExpr n:
                    if (n.Fun is MapStore) return true;
                    if (n.Fun is MapSelect) return n.Type != null && n.Type.IsMap;
                    if (n.Fun is IfThenElse) return IsMap(n.Args[1]);
                    if (n.Fun is FunctionCall fc)
                        return fc.Func != null && fc.Func.OutParams[0].TypedIdent.Type.IsMap;
                    return false;
                default:
                    return false;
            }
        }

        private object Abstract(Expr e, Frame f)
        {
            return IsMap(e) ? (object)Map(e, f) : Value(e, f);
        }

        private ulong[] Any(Expr e, Frame f)
        {
            return IsMap(e) ? Map(e, f).Any : Value(e, f);
        }

        // taint of a non-map expression
        private ulong[] Value(Expr e, Frame f)
        {
            switch (e)
            {
                case LiteralExpr _:
                    return null;
                case IdentifierExpr id:
                    return Lookup(id.Decl, f);
                case OldExpr o:
                    return Value(o.Expr, f);
                case NAryExpr n:
                    if (n.Fun is MapSelect)
                        return Select(n.Args[0], n.Args, 1, n.Args.Count, f);
                    if (n.Fun is FunctionCall fc && fc.Func != null)
                    {
                        int kind = Kind(fc.Func);
                        if (kind == 1) return Select(n.Args[0], n.Args, 1, 2, f);
                        if (kind == 3) return Value(Expand(fc.Func, n.Args), f);
                    }
                    ulong[] t = null;
                    foreach (var a in n.Args) t = TaintSet.Union(t, Any(a, f));
                    return t;
                default:
                    return FreeVariables(e, f);
            }
        }

        // taint of a map expression, per cell
        private MapTaint Map(Expr e, Frame f)
        {
            switch (e)
            {
                case IdentifierExpr id:
                    return LookupMap(id.Decl, f);
                case OldExpr o:
                    return Map(o.Expr, f);
                case NAryExpr n:
                    if (n.Fun is MapStore)
                        return Store(n.Args[0], n.Args, 1, n.Args.Count - 1, n.Args[n.Args.Count - 1], f);
                    if (n.Fun is IfThenElse)
                    {
                        var a = Map(n.Args[1], f);
                        var b = Map(n.Args[2], f);
                        var t = TaintSet.Union(TaintSet.Union(a.Any, b.Any), Value(n.Args[0], f));
                        return t == null ? MapTaint.Clean : MapTaint.All(t);
                    }
                    if (n.Fun is FunctionCall fc && fc.Func != null)
                    {
                        int kind = Kind(fc.Func);
                        if (kind == 2) return Store(n.Args[0], n.Args, 1, 2, n.Args[2], f);
                        if (kind == 3) return Map(Expand(fc.Func, n.Args), f);
                    }
                    ulong[] u = null;
                    foreach (var arg in n.Args) u = TaintSet.Union(u, Any(arg, f));
                    return u == null ? MapTaint.Clean : MapTaint.All(u);
                default:
                    var fv = FreeVariables(e, f);
                    return fv == null ? MapTaint.Clean : MapTaint.All(fv);
            }
        }

        private ulong[] Lookup(Variable v, Frame f)
        {
            if (v == null || v is BoundVariable) return null;
            if (IsMap(v)) return LookupMap(v, f).Any;
            if (f.Env.TryGetValue(v, out var val)) return val as ulong[];
            f.Env[v] = null; // an input of the path: a parameter of main, a havocked value, a constant
            return null;
        }

        private MapTaint LookupMap(Variable v, Frame f)
        {
            if (v == null || v is BoundVariable) return MapTaint.Clean;
            if (f.Pending != null && f.Pending.ContainsKey(v))
            {
                var defined = Finish(f, v);
                f.Env[v] = defined;
                return defined;
            }
            if (f.Env.TryGetValue(v, out var val)) return val as MapTaint ?? MapTaint.Clean;
            f.Env[v] = MapTaint.Clean;
            return MapTaint.Clean;
        }

        private ulong[] Select(Expr map, IList<Expr> args, int from, int to, Frame f)
        {
            var m = Map(map, f);
            ulong[] ti = null;
            for (int i = from; i < to; i++) ti = TaintSet.Union(ti, Any(args[i], f));
            if (ti != null) return TaintSet.Union(ti, m.Any);
            if (m.Any == null) return null;
            if (to - from == 1 && ModelValue(args[from], f, out var addr)) return m.Get(addr);
            return m.Any;
        }

        private MapTaint Store(Expr map, IList<Expr> args, int from, int to, Expr value, Frame f)
        {
            var m = Map(map, f);
            ulong[] ti = null;
            for (int i = from; i < to; i++) ti = TaintSet.Union(ti, Any(args[i], f));
            var tv = Any(value, f);
            if (ti != null)
            {
                // the cell written must not depend on a dropped call
                Need(ti);
                return m.Weak(TaintSet.Union(tv, ti));
            }
            if (tv == null && m.Any == null) return m;
            if (to - from == 1 && ModelValue(args[from], f, out var addr)) return m.Set(addr, tv);
            return tv == null ? m : m.Weak(tv);
        }

        // 1: f(M, p) = M[p]; 2: f(M, p, v) = M[p := v]; 3: another function with a body over maps; 0: opaque
        private int Kind(Function fn)
        {
            if (funcKind.TryGetValue(fn, out var k)) return k;
            k = 0;
            if (fn.Body is NAryExpr b)
            {
                bool formals = b.Args.Count == fn.InParams.Count;
                for (int i = 0; formals && i < b.Args.Count; i++)
                    formals = b.Args[i] is IdentifierExpr id && id.Decl == fn.InParams[i];
                if (formals && b.Fun is MapSelect && b.Args.Count == 2) k = 1;
                else if (formals && b.Fun is MapStore && b.Args.Count == 3) k = 2;
            }
            if (k == 0 && fn.Body != null &&
                (fn.InParams.Any(IsMap) || fn.OutParams[0].TypedIdent.Type.IsMap))
                k = 3;
            funcKind[fn] = k;
            return k;
        }

        private int expandDepth;

        private Expr Expand(Function fn, IList<Expr> args)
        {
            if (expandDepth > 32) throw new SliceGiveUp("function expansion too deep");
            var map = new Dictionary<Variable, Expr>();
            for (int i = 0; i < fn.InParams.Count; i++) map[fn.InParams[i]] = args[i];
            expandDepth++;
            try
            {
                return Substituter.Apply(Substituter.SubstitutionFromDictionary(map), fn.Body);
            }
            finally
            {
                expandDepth--;
            }
        }

        private sealed class IdCollector : ReadOnlyVisitor
        {
            public readonly List<Variable> Vars = new List<Variable>();
            public bool BoundToo;

            public override Expr VisitIdentifierExpr(IdentifierExpr node)
            {
                if (node.Decl != null && (BoundToo || !(node.Decl is BoundVariable))) Vars.Add(node.Decl);
                return base.VisitIdentifierExpr(node);
            }
        }

        // quantifiers, lambdas and the like: depends on everything mentioned
        private ulong[] FreeVariables(Expr e, Frame f)
        {
            var c = new IdCollector();
            c.VisitExpr(e);
            ulong[] t = null;
            foreach (var v in c.Vars) t = TaintSet.Union(t, Lookup(v, f));
            return t;
        }

        private static bool Mentions(Expr e, Variable v)
        {
            var c = new IdCollector { BoundToo = true };
            c.VisitExpr(e);
            return c.Vars.Contains(v);
        }

        #endregion

        #region Model values

        // The value the model gives an integer expression of this procedure instance.
        private bool ModelValue(Expr e, Frame f, out BigInteger value)
        {
            value = default;
            if (e is LiteralExpr lit && lit.isBigNum)
            {
                value = lit.asBigNum.ToBigInteger;
                return true;
            }
            return ModelString(e, f, out var text) && BigInteger.TryParse(text, out value);
        }

        private bool ModelString(Expr e, Frame f, out string value)
        {
            if (e is LiteralExpr lit)
            {
                value = lit.ToString();
                return true;
            }

            var key = e.ToString();
            if (f.ModelCache == null) f.ModelCache = new Dictionary<string, string>();
            if (f.ModelCache.TryGetValue(key, out value)) return value != null;
            value = null;
            try
            {
                if (f.Subst == null) BuildSubstitution(f);
                var t = si.prover.Context.BoogieExprTranslator.Translate(e);
                if (!MentionsUnmapped(t, f.Unmapped))
                {
                    var inst = substVisitor.Mutate(t, f.Subst);
                    ModelQueries++;
                    var r = si.prover.Evaluate(inst).GetAwaiter().GetResult();
                    value = r?.ToString();
                }
            }
            catch (Exception ex) when (!(ex is SliceGiveUp))
            {
                value = null;
            }
            if (value == null) ModelFailures++;
            f.ModelCache[key] = value;
            return value != null;
        }

        // Boogie builds a procedure instance by renaming the variables of the procedure's VC to fresh ones,
        // numbered in sequence (interface variables first, then the others), and keeps only the interface
        // ones. The interface variables are bound at the call site; the others are found by number in the
        // instance's VC.
        private readonly Dictionary<StratifiedVC, (VCExprSubstitution, HashSet<VCExprVar>)> substitutions =
            new Dictionary<StratifiedVC, (VCExprSubstitution, HashSet<VCExprVar>)>();

        private const string FreshPrefix = "SIV@";

        private static bool FreshNumber(VCExprVar v, out long n)
        {
            n = 0;
            return v.Name.StartsWith(FreshPrefix) && long.TryParse(v.Name.Substring(FreshPrefix.Length), out n);
        }

        private void BuildSubstitution(Frame f)
        {
            if (substitutions.TryGetValue(f.Svc, out var cached))
            {
                f.Subst = cached.Item1;
                f.Unmapped = cached.Item2;
                return;
            }

            var info = f.Svc.info;
            var own = f.Svc.interfaceExprVars;
            var dict = new Dictionary<VCExprVar, VCExpr>();
            var unmapped = new HashSet<VCExprVar>(info.privateExprVars);
            for (int i = 0; i < info.interfaceExprVars.Count; i++)
                dict[info.interfaceExprVars[i]] = f.Via != null ? f.Via.interfaceExprs[i] : own[i];

            if (own.Count > 0 && FreshNumber(own[0], out var first) && FreshNumber(own[own.Count - 1], out var last) &&
                last == first + own.Count - 1)
            {
                long lo = last + 1, hi = lo + info.privateExprVars.Count;
                var found = new Dictionary<long, VCExprVar>();
                var seen = new HashSet<VCExpr>(ReferenceEqualityComparer.Instance);
                var work = new Stack<VCExpr>();
                work.Push(f.Svc.vcexpr);
                while (work.Count > 0)
                {
                    var t = work.Pop();
                    if (!seen.Add(t)) continue;
                    if (t is VCExprVar v)
                    {
                        if (FreshNumber(v, out var n) && n >= lo && n < hi) found[n] = v;
                    }
                    else if (t is VCExprNAry nary)
                    {
                        for (int i = 0; i < nary.Arity; i++) work.Push(nary[i]);
                    }
                    else if (t is VCExprLet let)
                    {
                        foreach (var b in let) work.Push(b.E);
                        work.Push(let.Body);
                    }
                    else if (t is VCExprQuantifier q)
                        work.Push(q.Body);
                }

                for (int i = 0; i < info.privateExprVars.Count; i++)
                {
                    if (!found.TryGetValue(lo + i, out var v)) continue;
                    dict[info.privateExprVars[i]] = v;
                    unmapped.Remove(info.privateExprVars[i]);
                }
            }

            f.Unmapped = unmapped;
            f.Subst = new VCExprSubstitution(dict, new Dictionary<TypeVariable, Microsoft.Boogie.Type>());
            substitutions[f.Svc] = (f.Subst, f.Unmapped);
        }

        private static bool MentionsUnmapped(VCExpr e, HashSet<VCExprVar> unmapped)
        {
            if (unmapped.Count == 0) return false;
            var work = new Stack<VCExpr>();
            work.Push(e);
            int budget = 10000;
            while (work.Count > 0)
            {
                if (--budget < 0) return true;
                var t = work.Pop();
                if (t is VCExprVar v)
                {
                    if (unmapped.Contains(v)) return true;
                }
                else if (t is VCExprNAry n)
                {
                    for (int i = 0; i < n.Arity; i++) work.Push(n[i]);
                }
                else if (!(t is VCExprLiteral))
                    return true; // binders: not expected in an address
            }
            return false;
        }

        #endregion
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

    // Taint of a map: the cells that differ from the rest, and the taint of every other cell.
    internal sealed class MapTaint
    {
        public static readonly MapTaint Clean =
            new MapTaint(ImmutableDictionary<BigInteger, ulong[]>.Empty, null, null);

        private readonly ImmutableDictionary<BigInteger, ulong[]> cells;
        private readonly ulong[] rest;
        public readonly ulong[] Any; // a superset of the taint of every cell
        public ulong[] Rest => rest;
        public IEnumerable<BigInteger> Cells => cells.Keys;

        private MapTaint(ImmutableDictionary<BigInteger, ulong[]> cells, ulong[] rest, ulong[] any)
        {
            this.cells = cells;
            this.rest = rest;
            Any = any;
        }

        public static MapTaint All(ulong[] t)
        {
            return t == null ? Clean : new MapTaint(ImmutableDictionary<BigInteger, ulong[]>.Empty, t, t);
        }

        public ulong[] Get(BigInteger addr)
        {
            return cells.TryGetValue(addr, out var t) ? t : rest;
        }

        // a write to a known cell replaces what the cell held
        public MapTaint Set(BigInteger addr, ulong[] t)
        {
            var c = t == rest ? cells.Remove(addr) : cells.SetItem(addr, t);
            if (c.IsEmpty && rest == null) return Clean;
            return new MapTaint(c, rest, TaintSet.Union(Any, t));
        }

        // a write to an unknown cell may have reached any cell
        public MapTaint Weak(ulong[] t)
        {
            if (t == null) return this;
            var c = cells;
            foreach (var kv in cells) c = c.SetItem(kv.Key, TaintSet.Union(kv.Value, t));
            return new MapTaint(c, TaintSet.Union(rest, t), TaintSet.Union(Any, t));
        }
    }

    // Procedures that have a returning execution from every state that satisfies their preconditions.
    // Leaving a call to one of them open cannot hide a path that the callee would have blocked.
    //
    // A procedure is accepted when no path in it can stop an execution: its blocks are made of assignments,
    // havocs and calls to accepted procedures, and every branch has a way out for every case (a successor
    // without a condition, or one that starts with "assume c" next to one that starts with "assume !c").
    // Rejected: any other assume, recursion (so also the procedures that loop extraction makes), loops,
    // postconditions, where clauses.
    //
    // Preconditions are returned with the procedure; the slicer checks them at each call it leaves open.
    internal static class ReturningProcedures
    {
        public static Dictionary<string, List<Expr>> Compute(Program program)
        {
            var impls = new Dictionary<string, Implementation>();
            foreach (var impl in program.Implementations) impls[impl.Name] = impl;
            var memo = new Dictionary<string, bool>();
            var visiting = new HashSet<string>();

            bool Returns(string name)
            {
                if (memo.TryGetValue(name, out var known)) return known;
                if (!impls.TryGetValue(name, out var impl)) return false;
                if (!visiting.Add(name)) return false; // recursion
                var ok = Check(impl);
                visiting.Remove(name);
                memo[name] = ok;
                return ok;
            }

            bool Check(Implementation impl)
            {
                if (impl.Proc.Ensures.Any(e => !EnsuresOk(e, true))) return false;
                if (impl.InParams.Concat(impl.OutParams).Concat(impl.LocVars).Any(v => v.TypedIdent.WhereExpr != null))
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
                        if (cc.Proc.Name.StartsWith(StratifiedVerificationConditionGeneratorBase.recordProcName))
                            return true; // records a value for the trace
                        if (!PreconditionsCarryOver(cc.Proc, caller.Proc)) return false;
                        return impls.ContainsKey(cc.Proc.Name)
                            ? Returns(cc.Proc.Name)
                            : cc.Proc.Ensures.All(e => EnsuresOk(e, false));
                    default:
                        return false;
                }
            }

            foreach (var name in impls.Keys.ToList()) Returns(name);
            var ret = new Dictionary<string, List<Expr>>();
            foreach (var kv in memo)
            {
                if (kv.Value) ret[kv.Key] = Preconditions(impls[kv.Key].Proc);
            }
            return ret;
        }

        public static List<Expr> Preconditions(Procedure proc)
        {
            return proc.Requires.Select(r => r.Condition).Where(e => !IsTrue(e)).ToList();
        }

        private static bool IsTrue(Expr e)
        {
            return e is LiteralExpr l && l.IsTrue;
        }

        // The postcondition stratified inlining adds to every procedure with a body is not a constraint.
        private static bool EnsuresOk(Ensures e, bool hasBody)
        {
            if (IsTrue(e.Condition)) return true;
            return hasBody && e.Free && e.Attributes.FindBoolAttribute("si_fcall");
        }

        // A call inside an accepted procedure cannot be checked against a model. It is accepted when each
        // precondition of the callee is a precondition of the caller over globals the caller never changes.
        private static bool PreconditionsCarryOver(Procedure callee, Procedure caller)
        {
            var conditions = Preconditions(callee);
            if (conditions.Count == 0) return true;
            var have = new HashSet<string>(Preconditions(caller).Select(e => e.ToString()));
            var modified = new HashSet<Variable>(caller.Modifies.Select(m => m.Decl));
            foreach (var cond in conditions)
            {
                if (!have.Contains(cond.ToString())) return false;
                var vars = new VariableCollector();
                vars.VisitExpr(cond);
                if (vars.usedVars.Any(v => !(v is GlobalVariable) || modified.Contains(v))) return false;
            }
            return true;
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
