using System;
using System.Collections;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using System.Diagnostics;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Boogie;
using Microsoft.Boogie.VCExprAST;
using VC;
using Outcome = VC.VcOutcome;
using cba.Util;
using Microsoft.Boogie.GraphUtil;

namespace CoreLib
{
    /****************************************
    *           Pseudo macros               *
    ****************************************/

    // TODO: replace this with conventional functions
    public class MacroSI
    {
        public static void PRINT(int lvl, string s, params object[] args)
        {
            if (StratifiedInlining.StratifiedInliningVerbose >= lvl)
                Console.WriteLine(s, args);
        }

        public static void PRINT(string s, params object[] args) { PRINT(0, s, args); }

        public static void PRINT_DETAIL(string s, params object[] args) { PRINT(1, s, args); }

        public static void PRINT_DEBUG(string s, params object[] args) { PRINT(2, s, args); }
    }

    /****************************************
    * Class for statistical analysis        *
    ****************************************/

    public class Stats
    {
        public int numInlined = 0;
        public int vcSize = 0;
        public int bck = 0;
        public int stacksize = 0;
        public int calls = 0;
        public long time = 0;

        public void print()
        {
            Console.WriteLine("--------- Stats ---------");
            Console.WriteLine("number of functions inlined: " + numInlined);
            Console.WriteLine("number of backtracking: " + bck);
            Console.WriteLine("total number of assertions in Z3 stack: " + stacksize);
            Console.WriteLine("total number of Z3 calls: " + calls);
            Console.WriteLine("total time spent in Z3: (tick) " + time);
            Console.WriteLine("-------------------------");
        }
    }


    /****************************************
    *          Stratified Inlining          *
    ****************************************/

    /* stratified inlining technique */
    public class StratifiedInlining : StratifiedVerificationConditionGeneratorBase
    {
        public static readonly string ForceInlineAttr = "ForceInline";
        public static int StratifiedInliningVerbose = 0;
        public static int StackDepthBound = 0;

        public Stats stats;

        /* call-site to VC map -- used for trace construction */
        public Dictionary<StratifiedCallSite, StratifiedVC> attachedVC;
        public Dictionary<StratifiedVC, StratifiedCallSite> attachedVCInv;

        /* VC of main */
        private StratifiedVC mainVC;

        /*  Parent linking -- used only for computing the recursion depth */
        public Dictionary<StratifiedCallSite, StratifiedCallSite> parent;

        // Set of implementations
        HashSet<string> implementations;

        /* Call Tree after VerifyImplementation */
        private HashSet<string> CallTree;

        /* extra Recursion bound */
        public Dictionary<string, int> extraRecBound;

        /* Procedures that hit the recursion bound */
        public HashSet<string> procsHitRecBound;

        /* Forced inline procs */
        HashSet<string> forceInlineProcs;

        // verification start time
        DateTime startTime;

        // Path slicing (TraceSlicer), on with /pathSlicing
        internal readonly TraceSlicer slicer;
        internal readonly Dictionary<StratifiedVC, List<Block>> sliceTraceBlocks =
            new Dictionary<StratifiedVC, List<Block>>();
        // /pathSlicingCheck: when the slicer accepts a counterexample without inlining the calls it left
        // open, the search goes on without slicing and is kept to that path, so its outcome says whether the
        // path is an execution.
        internal readonly bool sliceCheck;
        internal bool sliceClaimed;
        internal List<VCExpr> slicePin; // the blocks of the accepted path, to be asserted

        // /outlineDivMod:byValue (OutlinedValues)
        internal readonly OutlinedValues values;
        // which blocks the solver's model takes, as far as they have been asked for
        private readonly Dictionary<VCExpr, bool> taken = new Dictionary<VCExpr, bool>();
        // the procedure whose formula the queries are about: where the path of a model starts
        private StratifiedVC valuesRoot;

        public HashSet<string> GetCallTree()
        {
            return CallTree;
        }

        public StratifiedInlining(Program program, string logFilePath, bool appendLogFile, Action<Implementation> PassiveImplInstrumentation) :
            base(TextWriter.Null, BoogieUtil.BoogieOptions, program, logFilePath, appendLogFile, new CheckerPool(BoogieUtil.BoogieOptions), PassiveImplInstrumentation)
        {
            stats = new Stats();
            InstallCodeExprConverter();

            this.extraRecBound = new Dictionary<string, int>();
            program.TopLevelDeclarations.OfType<Implementation>()
                .Iter(impl =>
                {
                    var b = QKeyValue.FindIntAttribute(impl.Attributes, BoogieVerify.ExtraRecBoundAttr, -1);
                    if (b != -1) extraRecBound.Add(impl.Name, b);
                });

            attachedVC = new Dictionary<StratifiedCallSite, StratifiedVC>();
            attachedVCInv = new Dictionary<StratifiedVC, StratifiedCallSite>();
            parent = new Dictionary<StratifiedCallSite, StratifiedCallSite>();
            implementations = new HashSet<string>(implName2StratifiedInliningInfo.Keys);

            forceInlineProcs = new HashSet<string>();

            // The slicer reads the trace from the block variables.
            if (BoogieVerify.options.PathSlicing && BoogieUtil.BoogieOptions.SIBoolControlVC &&
                BoogieUtil.BoogieOptions.UseProverEvaluate)
            {
                slicer = new TraceSlicer(this, program);
                sliceCheck = BoogieVerify.options.PathSlicingCheck;
            }

            if (BoogieVerify.options.DivModByValue && BoogieUtil.BoogieOptions.SIBoolControlVC &&
                BoogieUtil.BoogieOptions.UseProverEvaluate)
            {
                values = new OutlinedValues(this, program) { Checking = BoogieVerify.options.DivModCheckValues };
            }
        }

        private void InstallCodeExprConverter()
        {
            var absyIds = new ControlFlowIdMap<Absy>();
            var codeExprConverter = new VC.VerificationConditionGenerator.CodeExprConversionClosure(
                TextWriter.Null, BoogieUtil.BoogieOptions, absyIds, prover.Context);
            prover.Context.BoogieExprTranslator.SetCodeExprConverter(codeExprConverter.CodeExprToVerificationCondition);
        }

        /* depth in the call tree */
        public int StackDepth(StratifiedCallSite cs)
        {
            int i = 1;
            StratifiedCallSite iter = cs;
            while (parent.ContainsKey(iter))
            {
                iter = parent[iter]; /* previous callsite */
                i++;
            }
            return i;
        }

        /* depth of the recursion inlined so far */
        public int RecursionDepth(StratifiedCallSite cs)
        {
            int i = 1;
            StratifiedCallSite iter = cs;
            while (parent.ContainsKey(iter))
            {
                iter = parent[iter]; /* previous callsite */
                if (iter.callSite.calleeName == cs.callSite.calleeName)
                    i++; /* recursion */
            }
            return i;
        }

        /* Has this call-site reached the bound, given extraRecBound */
        public bool HasExceededRecursionDepth(StratifiedCallSite cs, int bound)
        {

            var i = RecursionDepth(cs);

            // Usual
            if (!extraRecBound.ContainsKey(cs.callSite.calleeName))
                return (i > bound);

            // Support extraRecBound
            return i > (bound + extraRecBound[cs.callSite.calleeName]);
        }

        /* for measuring Z3 stack */
        protected void Push()
        {
            stats.stacksize++;
            prover.Push();
            if (values != null) values.Pushed();
        }

        /* for measuring Z3 stack */
        protected void Pop()
        {
            stats.stacksize--;
            prover.Pop();
            if (values != null) values.Popped();
        }

        internal void PushScope()
        {
            Push();
        }

        internal void PopScope()
        {
            Pop();
        }

        // whether the solver's model goes on to `succ`, a successor of a block on its path
        internal bool Taken(StratifiedVC svc, Block succ)
        {
            var v = svc.blockToControlVar[succ];
            bool t;
            if (!taken.TryGetValue(v, out t))
            {
                t = (bool)prover.Evaluate(v).GetAwaiter().GetResult();
                taken[v] = t;
            }
            return t;
        }

        // Whether the Inconclusive returned by the last Fwd meant "the recursion
        // bound stopped us" as opposed to "the solver gave up" or "we could not
        // make progress". Boogie 3.5.6 deleted ConditionGeneration.Outcome.ReachedBound,
        // so all three now have to travel as Outcome.Inconclusive and the caller
        // cannot tell them apart from the value alone.
        public bool ReachedRecursionBound { get; private set; }

        public Outcome Fwd(HashSet<StratifiedCallSite> openCallSites, StratifiedInliningErrorReporter reporter, bool main, int recBound)
        {
            Outcome outcome = Outcome.Inconclusive;

            ForceInline(openCallSites, recBound);

            ReachedRecursionBound = false;
            var boundHit = false;
            while (true)
            {
                // Check timeout
                if (BoogieUtil.BoogieOptions.TimeLimit != 0)
                {
                    if ((DateTime.UtcNow - startTime).TotalSeconds > BoogieUtil.BoogieOptions.TimeLimit)
                    {
                        return Outcome.TimedOut;
                    }
                }

                MacroSI.PRINT_DEBUG("  - underapprox");
                boundHit = false;

                // underapproximate query
                Push();


                foreach (StratifiedCallSite cs in openCallSites)
                {
                    prover.Assert(cs.callSiteExpr, false);
                }

                MacroSI.PRINT_DEBUG("    - check");
                reporter.reportTrace = main;
                outcome = CheckVC(reporter);
                Pop();
                MacroSI.PRINT_DEBUG("    - checked: " + outcome);
                if (outcome != Outcome.Correct) break;

                MacroSI.PRINT_DEBUG("  - overapprox");
                // overapproximate query
                Push();
                foreach (StratifiedCallSite cs in openCallSites)
                {
                    // Stop if we've reached the recursion bound or
                    // the stack-depth bound (if there is one)
                    if (HasExceededRecursionDepth(cs, recBound) ||
                        (StackDepthBound > 0 &&
                        StackDepth(cs) > StackDepthBound))
                    {
                        prover.Assert(cs.callSiteExpr, false);
                        procsHitRecBound.Add(cs.callSite.calleeName);
                        //Console.WriteLine("Proc {0} hit rec bound of {1}", cs.callSite.calleeName, recBound);
                        boundHit = true;
                    }
                }
                MacroSI.PRINT_DEBUG("    - check");
                reporter.reportTrace = false;
                reporter.callSitesToExpand = new List<StratifiedCallSite>();
                reporter.sliceAccepted = false;
                reporter.sliceOverQuery = true;
                outcome = CheckVC(reporter);
                reporter.sliceOverQuery = false;
                Pop();
                AssertSlicePin();
                MacroSI.PRINT_DEBUG("    - checked: " + outcome);
                if (outcome != Outcome.Errors)
                {
                    if (boundHit && outcome == Outcome.Correct)
                    {
                        // Correct under the current bound, but we stopped short of
                        // some call sites: a bounded pass, not a solver failure.
                        outcome = Outcome.Inconclusive;
                        ReachedRecursionBound = true;
                    }

                    break; // done
                }
                if (reporter.sliceAccepted)
                {
                    // the counterexample depends on none of the open calls: it is a counterexample as it stands
                    MacroSI.PRINT_DEBUG("    - counterexample needs no further inlining");
                    outcome = Outcome.Errors;
                    break;
                }
                if (reporter.callSitesToExpand.Count == 0)
                    return Outcome.Inconclusive;

                ExpandAll(reporter.callSitesToExpand, openCallSites);

                ForceInline(openCallSites, recBound);
            }
            return outcome;
        }

        void ExpandAll(List<StratifiedCallSite> toExpand, HashSet<StratifiedCallSite> openCallSites)
        {
            foreach (var scs in toExpand)
            {
                openCallSites.Remove(scs);
                var svc = Expand(scs);
                if (svc != null)
                {
                    openCallSites.UnionWith(svc.CallSites);
                }
            }
        }

        // /pathSlicingCheck: the slicer has just accepted a path. From here on the search is kept to it, so
        // the outcome says whether it is an execution.
        void AssertSlicePin()
        {
            if (slicePin == null) return;
            foreach (var holds in slicePin) prover.Assert(holds, true);
            slicePin = null;
        }

        void ForceInline(HashSet<StratifiedCallSite> openCallSites, int recBound)
        {
            do
            {
                // force inline
                var toExpand = new HashSet<StratifiedCallSite>(openCallSites.Where(cs => forceInlineProcs.Contains(cs.callSite.calleeName)));
                // filter away ones that have reached the bound
                toExpand.RemoveWhere(cs => HasExceededRecursionDepth(cs, recBound) ||
                        (StackDepthBound > 0 &&
                        StackDepth(cs) > StackDepthBound));
                if (toExpand.Count == 0) break;

                foreach (var scs in toExpand)
                {
                    openCallSites.Remove(scs);
                    var svc = Expand(scs);
                    if (svc != null)
                    {
                        openCallSites.UnionWith(svc.CallSites);
                    }
                }

            } while (true);
        }

        /* verification */
        public override async Task<Outcome> VerifyImplementation(ImplementationRun run, VerifierCallback callback, CancellationToken cancellationToken)
        {
            var impl = run.Implementation;
            startTime = DateTime.UtcNow;
            sliceClaimed = false;
            slicePin = null;
            if (values != null) values.Active = true;
            await Task.CompletedTask;

            procsHitRecBound = new HashSet<string>();

            // Find all procedures that are "forced inline"
            forceInlineProcs.UnionWith(program.TopLevelDeclarations.OfType<Implementation>()
                .Where(p => BoogieUtil.checkAttrExists(ForceInlineAttr, p.Attributes) || BoogieUtil.checkAttrExists(ForceInlineAttr, p.Proc.Attributes))
                .Select(p => p.Name));

            // assert true to flush all one-time axioms, decls, etc
            prover.Assert(VCExpressionGenerator.True, true);

            MacroSI.PRINT_DEBUG("Starting forward approach...");

            Push();

            StratifiedVC svc = new StratifiedVC(implName2StratifiedInliningInfo[impl.Name], implementations);
            mainVC = svc;
            valuesRoot = svc;
            HashSet<StratifiedCallSite> openCallSites = new HashSet<StratifiedCallSite>(svc.CallSites);
            prover.Assert(svc.vcexpr, true);

            Outcome outcome;
            var reporter = new StratifiedInliningErrorReporter(callback, this, svc);


            #region Eager inlining
            // Eager inlining 
            for (int i = 1; i < cba.Util.BoogieVerify.options.StratifiedInlining && openCallSites.Count > 0; i++)
            {
                var nextOpenCallSites = new HashSet<StratifiedCallSite>();
                foreach (StratifiedCallSite scs in openCallSites)
                {
                    if (HasExceededRecursionDepth(scs, BoogieUtil.RecursionBound)) continue;

                    // With path slicing, a call that may be left open is not inlined up front; the search
                    // inlines it if a counterexample depends on it.
                    if (slicer != null && slicer.AlwaysReturns(scs.callSite.calleeName))
                    {
                        nextOpenCallSites.Add(scs);
                        continue;
                    }

                    var ss = Expand(scs);
                    if (ss != null) nextOpenCallSites.UnionWith(ss.CallSites);
                }
                openCallSites = nextOpenCallSites;
            }
            #endregion

            #region Repopulate Call Tree
            if (cba.Util.BoogieVerify.options.CallTree != null)
            {
                while (true)
                {
                    var toAdd = new HashSet<StratifiedCallSite>();
                    var toRemove = new HashSet<StratifiedCallSite>();
                    foreach (StratifiedCallSite scs in openCallSites)
                    {
                        if (!cba.Util.BoogieVerify.options.CallTree.Contains(GetPersistentID(scs))) continue;
                        toRemove.Add(scs);
                        var ss = Expand(scs);
                        if (ss != null) toAdd.UnionWith(ss.CallSites);
                        MacroSI.PRINT_DETAIL(string.Format("Eagerly inlining: {0}", scs.callSite.calleeName), 2);
                    }
                    openCallSites.ExceptWith(toRemove);
                    openCallSites.UnionWith(toAdd);
                    if (toRemove.Count == 0) break;
                }
            }

            #endregion

            // Stratified Search
            int currRecursionBound = 1;
            while (true)
            {
                procsHitRecBound = new HashSet<string>();

                outcome = Fwd(openCallSites, reporter, true, currRecursionBound);

                // timeout or OOM?
                if (outcome == Outcome.OutOfMemory || outcome == Outcome.TimedOut)
                    break;

                // Boogie 3.5.6 represents bound exhaustion as Inconclusive.
                if (outcome == Outcome.Inconclusive && procsHitRecBound.Count > 0 && currRecursionBound < BoogieUtil.RecursionBound)
                {
                    if (StratifiedInliningVerbose > 0)
                        Console.WriteLine("SI: Exhausted recursion bound of {0}", currRecursionBound);
                    currRecursionBound++;
                    continue;
                }

                if (outcome == Outcome.Inconclusive)
                    break;

                // outcome is either bound-hit Inconclusive with currRecBound == Max,
                // true Inconclusive, Errors, or Correct.
                break;
            }

            Pop();
            if (values != null)
            {
                values.Active = false;
                values.Finish(outcome == Outcome.Errors);
            }

            if (StratifiedInliningVerbose > 1)
                stats.print();

            if (values != null && values.Calls > 0 && StratifiedInliningVerbose > 0)
                values.Report("search");

            if (sliceClaimed)
            {
                // /pathSlicingCheck
                if (outcome == Outcome.Correct)
                    throw new InternalError("Path slicing accepted a counterexample that is not an execution");
                Console.WriteLine("Path slicing check: {0}",
                    outcome == Outcome.Errors ? "passed" : "undetermined (" + outcome + ")");
            }

            if (slicer != null && slicer.Runs > 0 && StratifiedInliningVerbose > 0)
            {
                Console.WriteLine(
                    "Path slicing: {0} counterexamples, {1} of {2} open calls left open, {3} depended on no open call, {4:F1} s",
                    slicer.Runs, slicer.OpenDropped, slicer.OpenSeen, slicer.Confirmed, slicer.Time.Elapsed.TotalSeconds);
                if (StratifiedInliningVerbose > 1)
                {
                    Console.WriteLine("Path slicing: left open: {0}", string.Join(", ",
                        slicer.DroppedByCallee.OrderByDescending(kv => kv.Value).Take(8).Select(kv => kv.Key + " x" + kv.Value)));
                    Console.WriteLine(
                        "Path slicing: kept {0} open calls whose callee might not return and {1} that a condition depends on ({2} only through quantified conditions), gave up {3} times",
                        slicer.KeptMayNotReturn, slicer.KeptCondition, slicer.KeptOnlyQuantified, slicer.GaveUp);
                    Console.WriteLine("Path slicing: {0} map reads, {1} found the write to their address, {2} stopped after too many writes",
                        slicer.Reads, slicer.ReadsByAddress, slicer.ReadsTooLong);
                    foreach (var kv in slicer.GaveUpWhy.OrderByDescending(kv => kv.Value).Take(5))
                        Console.WriteLine("Path slicing: gave up x{0}: {1}", kv.Value, kv.Key);
                }
            }

            #region Stash call tree
            if (cba.Util.BoogieVerify.options.CallTree != null)
            {
                CallTree = new HashSet<string>();
                var callsites = new HashSet<StratifiedCallSite>();
                callsites.UnionWith(parent.Keys);
                callsites.UnionWith(parent.Values);
                callsites.ExceptWith(openCallSites);
                callsites.Iter(scs => CallTree.Add(GetPersistentID(scs)));
            }
            #endregion

            return outcome;
        }

        // Inline
        private StratifiedVC Expand(StratifiedCallSite scs)
        {
            return Expand(scs, null, true, false);
        }

        private StratifiedVC Expand(StratifiedCallSite scs, string name, bool DoSubst, bool dontMerge)
        {
            MacroSI.PRINT_DEBUG("    ~ extend callsite " + scs.callSite.calleeName);
            stats.numInlined++;
            var svc = new StratifiedVC(implName2StratifiedInliningInfo[scs.callSite.calleeName], implementations);

            foreach (var newCallSite in svc.CallSites)
            {
                parent[newCallSite] = scs;
            }
            VCExpr toassert;

            if (DoSubst)
                toassert = prover.VCExprGen.Implies(scs.callSiteExpr, scs.Attach(svc));
            else
                toassert = prover.VCExprGen.Implies(scs.callSiteExpr, prover.VCExprGen.And(
                svc.vcexpr, AttachByEquality(scs, svc)));

            // /outlineDivMod:byValue: an outlined expression goes in as a function of its arguments
            if (values != null)
                toassert = values.Inline(scs, svc, toassert) ?? toassert;

            prover.LogComment("Inlining " + scs.callSite.calleeName + " from " + (parent.ContainsKey(scs) ? attachedVC[parent[scs]].info.Implementation.Name : "main"));

            stats.vcSize += SizeComputingVisitor.ComputeSize(toassert);

            if (name != null)
                prover.AssertNamed(toassert, true, name);
            else
                prover.Assert(toassert, true);

            attachedVC[scs] = svc;
            attachedVCInv[svc] = scs;
            return svc;
        }

        // Return unique call ID of a call site
        private int GetSiCallId(StratifiedCallSite scs)
        {
            return QKeyValue.FindIntAttribute(scs.callSite.Attributes, "si_unique_call", -1);
        }

        // Get persistent ID of a callsite
        private string GetPersistentID(StratifiedCallSite scs)
        {
            if (!parent.ContainsKey(scs))
                return string.Format("{0}_131_{1}", scs.callSite.calleeName, GetSiCallId(scs));

            var ret = GetPersistentID(parent[scs]);
            return string.Format("{0}_262_{1}_393_{2}", ret, scs.callSite.calleeName, GetSiCallId(scs));
        }

        // Get persistent ID of a VC
        private string GetPersistentID(StratifiedVC vc)
        {
            var ret = "";
            if (attachedVCInv.ContainsKey(vc))
            {
                var scs = attachedVCInv[vc];
                ret = GetPersistentID(scs);
            }
            return string.Format("{0}_262_{1}", ret, vc.info.Implementation.Name);
        }

        // 'Attach' inlined from Boogie/StratifiedVC.cs (and made static)
        // TODO: add it to Boogie/StratifiedVC.cs
        // ---------------------------------------- 
        // Original Attach works with interface variables renaming. We don't want this, as we backtrack sometimes.
        // We add an equality clause instead.
        public static VCExpr AttachByEquality(StratifiedCallSite callee, StratifiedVC svcCallee)
        {
            System.Diagnostics.Contracts.Contract.Assert(callee.callSite.interfaceExprs.Count == svcCallee.interfaceExprVars.Count);
            StratifiedInliningInfo info = svcCallee.info;
            ProverInterface prover = info.vcgen.prover;
            VCExpressionGenerator gen = prover.VCExprGen;

            VCExpr conjunction = VCExpressionGenerator.True;

            for (int i = 0; i < svcCallee.interfaceExprVars.Count; i++)
            {
                /* interface variables */
                VCExpr equality = gen.Eq(svcCallee.interfaceExprVars[i], callee.interfaceExprs[i]);
                conjunction = gen.And(equality, conjunction);
            }

            return conjunction;
        }

        private Outcome CheckVC(ProverInterface.ErrorHandler reporter)
        {
            if (values != null && values.Checking && valuesRoot != null && values.Any) return values.Check(reporter, valuesRoot);
            return CheckOnce(reporter);
        }

        internal Outcome CheckOnce(ProverInterface.ErrorHandler reporter)
        {
            taken.Clear();
            stats.calls++;
            var stopwatch = Stopwatch.StartNew();
            var (solverOutcome, _) = prover.CheckAssumptions(new List<VCExpr>(), reporter, CancellationToken.None).GetAwaiter().GetResult();
            stats.time += stopwatch.ElapsedTicks;
            return ConditionGeneration.ProverInterfaceOutcomeToConditionGenerationOutcome(solverOutcome);
        }

        public override Outcome FindLeastToVerify(Implementation impl, ref HashSet<string> allBoolVars)
        {
            var name2VC = new Dictionary<string, StratifiedVC>();
            var getSVC = new Func<string, StratifiedVC>(name =>
                {
                    if (name2VC.ContainsKey(name))
                        return name2VC[name];
                    var tt = new StratifiedVC(implName2StratifiedInliningInfo[name], implementations);
                    name2VC.Add(name, tt);
                    return tt;
                });

            // the values are not checked here: a counterexample that is not ruled out only makes the caller track
            // more variables
            var checking = values != null && values.Checking;
            if (values != null)
            {
                values.Active = true;
                values.Checking = false;
            }
            Push();

            StratifiedVC svc = getSVC(impl.Name);
            valuesRoot = svc;
            HashSet<StratifiedCallSite> openCallSites = new HashSet<StratifiedCallSite>(svc.CallSites);
            prover.Assert(svc.vcexpr, true);

            if (slicer == null)
            {
                // Now, inline everything
                while (openCallSites.Count != 0)
                {
                    var nextOpenCallSites = new HashSet<StratifiedCallSite>();
                    foreach (StratifiedCallSite scs in openCallSites)
                    {
                        var callee = getSVC(scs.callSite.calleeName);
                        foreach (var newCallSite in callee.CallSites)
                        {
                            nextOpenCallSites.Add(newCallSite);
                        }
                        var toassert = scs.Attach(callee);
                        toassert = prover.VCExprGen.Implies(scs.callSiteExpr, toassert);
                        prover.Assert(toassert, true);
                    }
                    openCallSites = nextOpenCallSites;
                }
            }
            else
            {
                // With path slicing the program can have calls that were left open on the counterexample;
                // their callees have bodies. Such a call stays open here until a query depends on it (see
                // refinementLoopCheckPath), so every query has the answer it has with all callees inlined
                // and the formulas hold only the callees that matter.
                refineOpen = new HashSet<StratifiedCallSite>();
                refineOpenSeen = refineInlined = refineChecked = 0;
                refineReporter = new StratifiedInliningErrorReporter(null, this, svc) { refinement = true };
                InlineForRefinement(openCallSites);
            }

            // Find all the boolean constants
            var allConsts = new HashSet<VCExprVar>();
            foreach (var decl in program.TopLevelDeclarations)
            {
                var constant = decl as Constant;
                if (constant == null) continue;
                if (!allBoolVars.Contains(constant.Name)) continue;
                var v = prover.Context.BoogieExprTranslator.LookupVariable(constant);
                allConsts.Add(v);
            }

            // Now, lets start the algo
            var min = refinementLoop(new EmptyErrorReporter(), new HashSet<VCExprVar>(), allConsts, allConsts);

            var ret = new HashSet<string>();
            foreach (var v in min)
            {
                ret.Add(v.Name);
            }
            allBoolVars = ret;

            if (refineOpen != null && refineOpenSeen > 0)
            {
                if (StratifiedInliningVerbose > 0)
                    Console.WriteLine("Path slicing: refinement inlined {0} of {1} calls left open", refineInlined, refineOpenSeen);
                if (sliceCheck)
                    Console.WriteLine("Path slicing check: passed (refinement, {0} queries)", refineChecked);
            }
            refineOpen = null;
            refineReporter = null;

            Pop();
            if (values != null)
            {
                values.Active = false;
                values.Checking = checking;
            }
            if (values != null && values.Calls > 0 && StratifiedInliningVerbose > 0)
                values.Report("refinement");

            return Outcome.Correct;
        }

        // FindLeastToVerify with path slicing: the calls that are open at the moment, the reporter that
        // slices the counterexamples of its queries, and counts for the statistics line
        private HashSet<StratifiedCallSite> refineOpen;
        private StratifiedInliningErrorReporter refineReporter;
        private int refineOpenSeen, refineInlined, refineChecked;

        // Inlines the given calls and what their callees call, except the calls that may be left open.
        private void InlineForRefinement(IEnumerable<StratifiedCallSite> sites)
        {
            var work = new Stack<StratifiedCallSite>(sites);
            while (work.Count > 0)
            {
                var scs = work.Pop();
                if (slicer.AlwaysReturns(scs.callSite.calleeName))
                {
                    if (refineOpen.Add(scs)) refineOpenSeen++;
                    continue;
                }
                foreach (var next in Expand(scs).CallSites) work.Push(next);
            }
        }

        // /pathSlicingCheck: whether the query is unsatisfiable with every open call inlined. Leaves the
        // solver and the open calls as they were.
        private bool RuledOutWithAllInlined(List<VCExpr> assumptions)
        {
            Push();
            foreach (var a in assumptions) prover.Assert(a, true);
            var work = new Stack<StratifiedCallSite>(refineOpen);
            while (work.Count > 0)
            {
                var scs = work.Pop();
                var body = new StratifiedVC(implName2StratifiedInliningInfo[scs.callSite.calleeName], implementations);
                prover.Assert(prover.VCExprGen.Implies(scs.callSiteExpr, scs.Attach(body)), true);
                foreach (var next in body.CallSites) work.Push(next);
            }
            var o = CheckVC(new EmptyErrorReporter());
            Pop();
            if (o != Outcome.Correct && o != Outcome.Errors)
                throw new cba.Util.InternalError(string.Format("z3 ran out of resources in RefinementLoop: {0}", o));
            return o == Outcome.Correct;
        }

        private HashSet<VCExprVar> refinementLoop(ProverInterface.ErrorHandler reporter, HashSet<VCExprVar> trackedVars, HashSet<VCExprVar> trackedVarsUpperBound, HashSet<VCExprVar> allVars)
        {
            Debug.Assert(trackedVars.IsSubsetOf(trackedVarsUpperBound));

            // If we already know the fate of all vars, then we're done.
            if (trackedVars.Count == trackedVarsUpperBound.Count)
                return new HashSet<VCExprVar>(trackedVars);

            // See if we already have enough variables tracked
            var success = refinementLoopCheckPath(reporter, trackedVars, allVars);
            if (success)
            {
                // We have enough
                return new HashSet<VCExprVar>(trackedVars);
            }

            // If all that remains is 1 variable, then we know that we must track it
            if (trackedVars.Count + 1 == trackedVarsUpperBound.Count)
                return new HashSet<VCExprVar>(trackedVarsUpperBound);

            // Partition the remaining set of variables
            HashSet<VCExprVar> part1, part2;
            var temp = new HashSet<VCExprVar>(trackedVarsUpperBound);
            temp.ExceptWith(trackedVars);
            Partition<VCExprVar>(temp, out part1, out part2);

            // First half
            var fh = new HashSet<VCExprVar>(trackedVars); fh.UnionWith(part2);
            var s1 = refinementLoop(reporter, fh, trackedVarsUpperBound, allVars);

            var a = new HashSet<VCExprVar>(part1); a.IntersectWith(s1);
            var b = new HashSet<VCExprVar>(part1); b.ExceptWith(s1);
            var c = new HashSet<VCExprVar>(trackedVarsUpperBound); c.ExceptWith(b);
            a.UnionWith(trackedVars);

            // Second half
            return refinementLoop(reporter, a, c, allVars);
        }

        private bool refinementLoopCheckPath(ProverInterface.ErrorHandler reporter, HashSet<VCExprVar> varsToSet, HashSet<VCExprVar> allVars)
        {
            var assumptions = new List<VCExpr>();
            var query = new HashSet<string>();
            varsToSet.Iter(v => query.Add(v.Name));

            prover.LogComment("FindLeast: Query Begin");

            foreach (var c in allVars)
            {
                if (varsToSet.Contains(c))
                {
                    assumptions.Add(c);
                }
                else
                {
                    assumptions.Add(prover.VCExprGen.Not(c));
                }
            }

            while (true)
            {
                // With path slicing some calls are open (see FindLeastToVerify). An unsatisfiable query is
                // unsatisfiable with their callees inlined too. A satisfiable one is sliced: if the path
                // the solver found depends on none of the open calls, it is a path with the callees
                // inlined as well; otherwise the calls it depends on are inlined and the query is asked
                // again.
                var slicing = refineOpen != null && refineOpen.Count > 0;
                if (slicing)
                {
                    refineReporter.callSitesToExpand = new List<StratifiedCallSite>();
                    refineReporter.sliceAccepted = false;
                    refineReporter.sliceOverQuery = true;
                }
                var o = CheckAssumptions(slicing ? refineReporter : reporter, assumptions);
                if (slicing) refineReporter.sliceOverQuery = false;
                if (o != Outcome.Correct && o != Outcome.Errors)
                    throw new cba.Util.InternalError(string.Format("z3 ran out of resources in RefinementLoop: {0}", o));

                if (o == Outcome.Errors && slicing && !refineReporter.sliceAccepted &&
                    refineReporter.callSitesToExpand.Count > 0)
                {
                    var inlined = false;
                    foreach (var scs in refineReporter.callSitesToExpand)
                    {
                        if (!refineOpen.Remove(scs)) continue;
                        inlined = true;
                        refineInlined++;
                        InlineForRefinement(Expand(scs).CallSites);
                    }
                    if (inlined) continue;
                }

                if (o == Outcome.Errors && slicing && sliceCheck)
                {
                    refineChecked++;
                    if (RuledOutWithAllInlined(assumptions))
                        throw new cba.Util.InternalError("Path slicing accepted a counterexample that is not an execution");
                }

                prover.LogComment("FindLeast: Query End");
                return (o == Outcome.Correct);
            }
        }

        private Outcome CheckAssumptions(ProverInterface.ErrorHandler reporter, List<VCExpr> assumptions)
        {
            if (assumptions.Count == 0)
            {
                return CheckVC(reporter);
            }

            Push();
            foreach (var a in assumptions)
            {
                prover.Assert(a, true);
            }
            Outcome ret = CheckVC(reporter);
            Pop();
            return ret;
        }

        private static void Partition<T>(HashSet<T> values, out HashSet<T> part1, out HashSet<T> part2)
        {
            part1 = new HashSet<T>();
            part2 = new HashSet<T>();
            var size = values.Count;
            var crossed = false;
            var curr = 0;
            foreach (var s in values)
            {
                if (crossed) part2.Add(s);
                else part1.Add(s);
                curr++;
                if (!crossed && curr >= size / 2) crossed = true;
            }
        }
    }

    /****************************************
    *      Counter-example Generation       *
    ****************************************/

    public class EmptyErrorReporter : ProverInterface.ErrorHandler
    {
        public EmptyErrorReporter() : base(BoogieUtil.BoogieOptions) { }
        public override void OnModel(IList<string> labels, Model model, SolverOutcome proverOutcome) { }
    }

    public class InsufficientDetailsToConstructCexPath : Exception
    {
        public InsufficientDetailsToConstructCexPath(string msg) : base(msg) { }

    }

    public class StratifiedInliningErrorReporter : ProverInterface.ErrorHandler
    {
        StratifiedInlining si;
        public VerifierCallback callback;
        StratifiedVC mainVC;
        public static TimeSpan ttime = TimeSpan.Zero;

        public bool reportTrace;
        public bool reportTraceIfNothingToExpand;

        // sliceOverQuery is set for the overapproximate query, whose counterexample is to be sliced;
        // sliceAccepted says that the counterexample depends on none of the open calls
        public bool sliceOverQuery;
        public bool sliceAccepted;

        // set for the queries of FindLeastToVerify: nothing is reported, and /pathSlicingCheck is done there
        public bool refinement;

        public List<StratifiedCallSite> callSitesToExpand;
        List<Tuple<int, int>> orderedStateIds;

        // /outlineDivMod:byValue: while hold is set, no counterexample is reported
        public bool hold;

        public StratifiedInliningErrorReporter(VerifierCallback callback, StratifiedInlining si, StratifiedVC mainVC)
            : base(BoogieUtil.BoogieOptions)
        {
            this.callback = callback;
            this.si = si;
            this.mainVC = mainVC;
            this.reportTrace = false;
            this.reportTraceIfNothingToExpand = false;
        }

        public override int StartingProcId()
        {
            return mainVC.id;
        }

        private Absy Label2Absy(string procName, string label)
        {
            throw new NotImplementedException("Label-based trace reconstruction is not supported with Boogie 3.5.6. Use SIBoolControlVC mode.");
        }

        public override void OnProverError(string message)
        {
            // Panic, shutdown!
            Console.WriteLine("Corral encountered a prover error. Giving up.");
            Console.Out.Flush();

            // Give a few seconds to the prover to shutdown
            var t1 =
            System.Threading.Tasks.Task.Run(async () =>
            {
                await System.Threading.Tasks.Task.Delay(5 * 1000);
                Environment.Exit(-1);
            });

            var t2 =
                System.Threading.Tasks.Task.Run(() => { si.prover.Close(); });

            System.Threading.Tasks.Task.WaitAll(t1, t2);
        }

        public override void OnModel(IList<string> labels, Model model, SolverOutcome proverOutcome)
        {
            // Timeout?
            if (proverOutcome != SolverOutcome.Invalid)
                return;

            var start = DateTime.Now;
            List<Absy> absyList = GetAbsyTrace(mainVC, labels);
            orderedStateIds = new List<Tuple<int, int>>();
            sliceAccepted = false;
            if (si.slicer != null) si.sliceTraceBlocks.Clear();

            var cex = NewTrace(mainVC, absyList, model);

            // Path slicing: keep only the open calls the counterexample depends on. If there is none, the
            // counterexample stands as it is. As elsewhere in Corral, a counterexample is taken whether the solver
            // answered "sat" or "unknown".
            var slicing = si.slicer != null && !si.sliceClaimed && sliceOverQuery && cex != null &&
                          callSitesToExpand != null;
            if (slicing && callSitesToExpand.Count > 0)
            {
                var allOpen = callSitesToExpand;
                callSitesToExpand = si.slicer.Slice(mainVC, si.sliceTraceBlocks, callSitesToExpand);
                if (callSitesToExpand.Count == 0 && si.sliceCheck && !refinement)
                {
                    si.sliceClaimed = true;
                    var pin = new List<VCExpr>();
                    foreach (var kv in si.sliceTraceBlocks)
                    foreach (var b in kv.Value)
                    {
                        if (kv.Key.blockToControlVar != null && kv.Key.blockToControlVar.TryGetValue(b, out var holds))
                            pin.Add(holds);
                    }
                    si.slicePin = pin;
                    callSitesToExpand = allOpen;
                }
                else if (callSitesToExpand.Count == 0)
                {
                    sliceAccepted = true;
                    if (!refinement) Report(cex);
                    ttime += (DateTime.Now - start);
                    return;
                }
            }
            if (si.slicer != null) si.sliceTraceBlocks.Clear();
            //cex.PrintModel();

            if (StratifiedInlining.StratifiedInliningVerbose > 2)
                cex.Print(6, Console.Out);

            if (cex != null && (reportTrace ||
                (reportTraceIfNothingToExpand && callSitesToExpand.Count == 0)))
            {
                Report(cex);
                //this.PrintModel(model);
            }
            ttime += (DateTime.Now - start);
        }

        private void Report(Counterexample cex)
        {
            if (!hold) callback.OnCounterexample(cex, null);
        }

        // returns a list of blocks followed by a fake assert
        private List<Absy> GetAbsyTrace(StratifiedVC svc, IList<string> labels)
        {
            if (BoogieUtil.BoogieOptions.SIBoolControlVC)
                return GetAbsyTraceBoolControlVC(svc);
            else
                return GetAbsyTraceControlFlowVariable(svc, labels);
        }

        private List<Absy> GetAbsyTraceControlFlowVariable(StratifiedVC svc, IList<string> labels)
        {
            var ret = new List<Absy>();
            foreach (var label in labels)
            {
                ret.Add(Label2Absy(svc.info.Implementation.Name, label));
            }
            return ret;
        }

        private List<Absy> GetAbsyTraceBoolControlVC(StratifiedVC svc)
        {
            Debug.Assert(BoogieUtil.BoogieOptions.UseProverEvaluate, "Must use prover evaluate option with boolControlVC");

            var ret = new List<Absy>();
            var impl = svc.info.Implementation;
            var block = impl.Blocks[0];

            while (true)
            {
                ret.Add(block);
                var gc = block.TransferCmd as GotoCmd;
                if (gc == null) break;
                Block next = null;
                foreach (var succ in gc.LabelTargets)
                {
                    var succtaken = si.Taken(svc, succ);
                    if (succtaken)
                    {
                        next = succ;
                        break;
                    }
                }
                Debug.Assert(next != null, "Must find a successor");
                Debug.Assert(!ret.Contains(next), "CFG cannot be cyclic");
                block = next;
            }

            // fake assert
            ret.Add(new AssertCmd(Token.NoToken, Expr.True));

            return ret;
        }

        // the blocks of a callee without branches, followed by a fake assert
        private static List<Absy> StraightTrace(StratifiedVC svc)
        {
            var ret = new List<Absy>();
            var block = svc.info.Implementation.Blocks[0];
            while (true)
            {
                ret.Add(block);
                var gc = block.TransferCmd as GotoCmd;
                if (gc == null || gc.LabelTargets.Count != 1 || ret.Contains(gc.LabelTargets[0])) break;
                block = gc.LabelTargets[0];
            }
            ret.Add(new AssertCmd(Token.NoToken, Expr.True));
            return ret;
        }

        private Counterexample NewTrace(StratifiedVC svc, List<Absy> absyList, Model model)
        {
            // assume that the assertion is in the last place??
            AssertCmd assertCmd = (AssertCmd)absyList[absyList.Count - 1];
            List<Block> trace = new List<Block>();
            var calleeCounterexamples = new Dictionary<TraceLocation, CalleeCounterexampleInfo>();
            for (int j = 0; j < absyList.Count - 1; j++)
            {
                Block b = (Block)absyList[j];
                trace.Add(b);
                if (svc.callSites.ContainsKey(b))
                {
                    foreach (StratifiedCallSite scs in svc.callSites[b])
                    {
                        if (!si.attachedVC.ContainsKey(scs))
                        {
                            if (callSitesToExpand == null)
                                callSitesToExpand = new List<StratifiedCallSite>();

                            callSitesToExpand.Add(scs);
                            if (si.slicer != null)
                            {
                                // a call without a callee trace, so that the calls of the block stay in step
                                // when the trace is mapped back to the program
                                calleeCounterexamples[new TraceLocation(trace.Count - 1, scs.callSite.numInstr)] =
                                    new CalleeCounterexampleInfo(null, new List<object>());
                            }
                        }
                        else
                        {
                            // an outlined expression is one path, and its block variables may not be in
                            // the solver (/outlineDivMod:byValue)
                            List<Absy> calleeAbsyList = si.values != null && si.values.Handles(scs)
                                ? StraightTrace(si.attachedVC[scs])
                                : GetAbsyTrace(si.attachedVC[scs], null);
                            var calleeCounterexample = NewTrace(si.attachedVC[scs], calleeAbsyList, model);
                            calleeCounterexamples[new TraceLocation(trace.Count - 1, scs.callSite.numInstr)] =
                            new CalleeCounterexampleInfo(calleeCounterexample, new List<object>());
                        }
                    }
                }
                if (svc.recordProcCallSites.ContainsKey(b) && (model != null || BoogieUtil.BoogieOptions.UseProverEvaluate))
                {
                    foreach (StratifiedCallSite scs in svc.recordProcCallSites[b])
                    {
                        var args = new List<object>();
                        foreach (VCExpr expr in scs.interfaceExprs)
                        {
                            if (model == null && BoogieUtil.BoogieOptions.UseProverEvaluate)
                            {
                                args.Add(svc.info.vcgen.prover.Evaluate(expr).GetAwaiter().GetResult());
                            }
                            else
                            {
                                if (expr is VCExprIntLit)
                                {
                                    args.Add(model.MkElement((expr as VCExprIntLit).Val.ToString()));
                                }
                                else if (expr == VCExpressionGenerator.True)
                                {
                                    args.Add(model.MkElement("true"));
                                }
                                else if (expr == VCExpressionGenerator.False)
                                {
                                    args.Add(model.MkElement("false"));
                                }
                                else if (expr is VCExprVar)
                                {
                                    var idExpr = expr as VCExprVar;
                                    var prover = svc.info.vcgen.prover;
                                    string name = prover.Context.Lookup(idExpr);
                                    Model.Func f = model.TryGetFunc(name);
                                    if (f != null)
                                    {
                                        var val = f.GetConstant();
                                        if (val is Model.DatatypeValue)
                                        {
                                            args.Add(GenerateTraceValue(val));
                                        }
                                        else
                                        {
                                            args.Add(val);
                                        }
                                    }
                                }
                                else
                                {
                                    Debug.Assert(false);
                                }
                            }
                        }
                        calleeCounterexamples[new TraceLocation(trace.Count - 1, scs.callSite.numInstr)] =
                            new CalleeCounterexampleInfo(null, args);
                    }
                }
            }

            if (si.slicer != null) si.sliceTraceBlocks[svc] = trace;

            Block lastBlock = (Block)absyList[absyList.Count - 2];
            Counterexample newCounterexample = VC.VerificationConditionGenerator.AssertCmdToCounterexample(BoogieUtil.BoogieOptions, assertCmd, lastBlock.TransferCmd, trace, null, model, svc.info.mvInfo, si.prover.Context, null);
            newCounterexample.AddCalleeCounterexample(calleeCounterexamples);
            return newCounterexample;
        }

        private String GenerateTraceValue(Model.Element element)
        {
            var str = new System.IO.StringWriter();
            if (element is Model.DatatypeValue)
            {
                var val = (Model.DatatypeValue)element;
                if (val.ConstructorName == "_" && val.Arguments[0].ToString() == "(as-array)")
                {
                    var parens = val.Arguments[1].ToString();
                    var func = element.Model.TryGetFunc(parens.Substring(1, parens.Length - 2));
                    if (func != null)
                    {
                        str.Write("{");
                        var appCount = 0;
                        foreach (var app in func.Apps)
                        {
                            if (appCount++ > 0)
                                str.Write(",");
                            str.Write("\"");
                            var argCount = 0;
                            foreach (var arg in app.Args)
                            {
                                if (argCount++ > 0)
                                    str.Write(",");
                                str.Write(GenerateTraceValue(arg));
                            }
                            str.Write("\":{0}", GenerateTraceValue(app.Result));
                        }
                        if (func.Else != null)
                        {
                            if (func.AppCount > 0)
                                str.Write(",");
                            str.Write("\"*\":{0}", GenerateTraceValue(func.Else));
                        }
                        str.Write("}");
                    }
                }
            }
            if (str.ToString() == "")
                str.Write(element.ToString().Replace(" ", "").Replace("(", "").Replace(")", ""));
            return str.ToString();
        }
    }

}
