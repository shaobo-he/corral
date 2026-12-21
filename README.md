# mini-corral

[![License][license-badge]](LICENSE.txt)
[![CI][ci-badge]][ci]

**mini-corral** is a trimmed-down [Corral](https://github.com/boogie-org/corral)
tailored for the [SMACK](https://github.com/smackers/smack) verification
toolchain. It keeps only the code paths that SMACK actually exercises (see
SMACK's `top.py` and `svcomp/utils.py`) and drops everything else.

> **Branch note.** This is the `mini-corral-boogie-3.x` branch: the
> `mini-corral` baseline ported from **Boogie 2.9.1 to Boogie 3**, currently
> **3.5.8**. Its verification behavior is meant to match the `mini-corral`
> branch; only the Boogie dependency and the code adapting to its API differ.
>
> The branch follows Boogie's 3.x releases: a version bump lands here rather
> than on a new branch, and each release tag names the Boogie version it was
> built against. `mini-corral-boogie-3.5.7` is its frozen predecessor.

Corral is a solver for the reachability modulo theories problem: given a Boogie
program, it looks for an execution that reaches an `assert` violation, using
stratified inlining over a bounded recursion depth plus variable-abstraction
refinement. Learn more about upstream Corral here:
http://research.microsoft.com/en-us/projects/verifierq

## What is different from upstream Corral

Relative to `boogie-org/corral` master, this branch removes about 45k lines
from `source/` (61 C# files down to 29). The verification behavior on SMACK's
invocations is unchanged — every removal was validated against a golden-output
harness (including SV-COMP mode) and the regression suite.

**Concurrency is supported for SMACK's `--pthread` programs.** A program with
`async` calls is checked under the context bound `/k` by upstream's
sequentialization: `StormInstrumentationPass` with `Instrumenter`,
`InstrumentAsyncCalls`, `VariableManager`, `InstrumentationPolicy` and
`WellFormedProg`, plus the refinement over all interleavings of a counterexample
in `Driver.checkAndRefine`. They were restored from upstream, limited to the
code that upstream Corral runs on SMACK's pthread programs with SMACK's flags,
which was found by line coverage of upstream on those programs minus its
coverage on sequential ones.

Removed, among others:

- **DAG inlining** (`DI`/`DagOracle`/`IndexComputer`/`ProgramDisjointness`),
  dead since `useDI=false`, plus the forward/backward search and the alternate
  stratified-inlining strategies. `StratifiedInlining.cs` is now the plain
  forward loop, the refinement entry point, and the error reporter.
- Deep-assert passes, static inlining, and the static-analysis stack
  (`StaticAnalysis`, `WeightDomains`, `LiveVariableAnalysis`, `ModSet`,
  `Coverage`, `ErrorProjection`, `RewriteCallDontCare`).
- The `AddOns/` tree (FastAVN, AngelicVerifierNull, AliasAnalysis, PropInst) and
  their regressions.

The stdout signals SMACK greps for are preserved verbatim: `Exhausted recursion
bound of N`, `Verifying program while tracking`, `Program has no bugs`, and
`This assertion can fail`.

## The Boogie 3 port

The `Boogie.ExecutionEngine` package reference in
[`source/Directory.Build.props`](source/Directory.Build.props) is pinned to
**3.5.8** (`mini-corral` is on 2.9.1). Adapting to that API required, among
other things:

- Keeping `SIBoolControlVC` paired with prover evaluation across program, path,
  and refinement verification, and installing Boogie's `CodeExpr` converter so
  code-expression inputs do not crash stratified bool-control VC generation.
- Preserving the recursion-bound retry behavior after Boogie folded bound
  exhaustion into `Inconclusive`.
- Preserving legacy async-call handling during resolve/typecheck, and
  normalizing procedure links before modifies inference.
- Passing `MeasureCmds`, which 3.5.7 made a required `Procedure` constructor
  parameter, at every place corral builds one.
- In the restored concurrency code: Boogie 3 has no `yield` statement, so
  `InstrumentationPolicy.isYield` is always false; `Block.widenBlock` and
  `GotoCmd.labelNames` are now `WidenBlock` and `LabelNames`.

## Building and running

### Prebuilt binaries

[Releases](https://github.com/shaobo-he/corral/releases) carry self-contained
binaries for Linux x64, Windows x64 and macOS arm64. They need no .NET
installation: unpack the archive and run `corral`. Each archive is tested
against the regression suite on its own platform before it is attached.

To cut a release, push a tag named `mini-corral-*` (for example
`mini-corral-boogie-3.5.8-r1`). The [Release workflow](.github/workflows/release.yml)
builds and tests the archives and attaches them to a draft release; publish it
with `gh release edit <tag> --draft=false`.

### Building from source

Build with [.NET 10](https://dotnet.microsoft.com):

```console
$ dotnet build source/Corral.sln
```

Then run the generated executable:

```console
$ source/Corral/bin/Debug/net10.0/corral input.bpl /recursionBound:10
```

Note that this fork is **not** published to NuGet — `dotnet tool install
--global Corral` installs upstream Corral, not mini-corral.

### SMT solver

Running mini-corral requires [Z3](https://github.com/Z3Prover/z3) on `PATH`. CI
tests against Z3 5.0.0.

### Flags

Only the SMACK-compatible subset is accepted; unknown flags are a usage error.
Run `corral` with no arguments for the same list.

| Flag | Meaning |
| --- | --- |
| `/k:n` | Execution context bound (default 2) |
| `/main:str` | Entry procedure name |
| `/recursionBound:n` | Recursion depth bound (default 1) |
| `/trackAllVars` | Track all shared variables |
| `/track:str` | Track shared variable `str` from the start; can be repeated |
| `/pathSlicing` | Inline a call only when the counterexample depends on what it returns — see the note below |
| `/pathSlicingCheck` | `/pathSlicing`, and check each counterexample it accepts (for testing) |
| `/outlineDivMod` | Move the assignments that use `div` or `mod` into procedures |
| `/outlineDivMod:byValue` | `/outlineDivMod`, and an inlined one is a function of its arguments whose results are checked on numbers — see the note below |
| `/useArrayTheory` | Use *extensional* arrays — see the note below |
| `/useProverEvaluate` | Use prover evaluate mode |
| `/timeLimit:n` | Z3 timeout in seconds |
| `/cex:n` | Maximum number of counterexamples (default 1) |
| `/maxStaticLoopBound:n` | Upper bound on minimum loop iterations |
| `/tryCTrace` | Emit a C-style error trace |
| `/noTraceOnDisk` | Do not write trace files to disk |
| `/printDataValues:n` | Print data values in the trace |
| `/v:n` | Verbosity level |
| `/bopt:str` | Pass-through option for Boogie |

`/flags:filename` reads additional flags from `filename`.

**`/useArrayTheory` means something different here than on `mini-corral`.**
The pinned Boogie no longer takes a `/useArrayTheory` switch — array theory is always
on — so the port stopped forwarding one. What is left is the extensionality
setting: the default (flag absent) still adds
`/proverOpt:O:smt.array.extensional=false`, and passing `/useArrayTheory` now
only suppresses that, leaving Z3's extensional arrays in place. The flag is
still accepted and parsed; it just no longer switches array theory on.

**`/pathSlicing`.** Stratified inlining asks the solver for a counterexample in which
the calls that are not inlined yet may return anything, and then inlines every such
call on that counterexample. With `/pathSlicing`, Corral first follows the
counterexample and works out which of those calls it depends on: the ones whose
results reach a condition of the path (a branch it takes, an assumption, the failing
assertion), and the ones that may not return. Values in the solver's model are not
used. A read from a map goes back through the path's writes to that map: a write to
the same address gives the value read, a write to a different address is skipped, and
any other write counts with its address and value. Addresses are compared as sums of
values and a constant, using the path's definitions. Only the calls found are inlined.
If there is none, the counterexample is reported as it is; as elsewhere in Corral,
it is taken whether the solver answered "sat" or "unknown". The other calls are left
as calls, also in the reported trace. `/outlineDivMod` turns `x := e` into a call
when `e` uses `div` or `mod`, so that these expressions get the same treatment;
assignments with the same `e` up to the names of its local variables share one
procedure, and an `e` without variables is left alone. `/pathSlicingCheck` is for
testing `/pathSlicing`: when a counterexample is accepted with calls left out, the
search goes on without slicing, kept to that path, and Corral fails with an internal
error if the path turns out not to be an execution.

**`/outlineDivMod:byValue`.** A query with many `div` and `mod` operations can take the
solver very long, although a counterexample needs only one value for each expression,
and a proof often needs none. With this option, inlining a call made by
`/outlineDivMod` puts `x == F(v1, ..., vn)` into the query instead of `x == e`, where
`F` is a function the solver knows nothing about. The values matter only where Corral
checks a counterexample with all variables, to tell a true bug from a false one. There
it computes the value of `e` itself. Where a value is wrong, the true one is added as a
fact about `F`, and the query is asked again with the arguments up to that call kept.
If that leaves no counterexample, other arguments are tried. A call gets `e` itself
once that has happened to it as many times as `e` has `div` and `mod` operations. If
the counterexample turns out to be false, the expressions whose values were corrected
are in every later query. An expression with one such operation is inlined as without
the option. Like `/pathSlicing`, the option has an effect only with
`/useProverEvaluate`.

## Regressions

The tests live in `test/regression` (102 cases listed in `Files`; each line is a
`.bpl` path plus the expected outcome, `b` for buggy or `c` for correct). Run
them all with:

```console
$ cd test/regression && perl check.pl
```

Set `CONFIGURATION=Release` to test the release build. A single test can also be
run directly:

```console
$ cd test/regression/001 && ${CORRAL_EXE} 001.bpl /flags:config
```

Tests for removed features (`/track`, `/concat`, `/cooperative`,
`/staticInlining`, `/stackDepthBound`, `/noTrace`, `fwdbck`) have been pruned
along with the code. The concurrent tests that use only the flags above are
kept.

[license-badge]: https://img.shields.io/github/license/shaobo-he/corral?color=blue
[ci]:            https://github.com/shaobo-he/corral/actions/workflows/test.yml?query=branch%3Amini-corral-boogie-3.x
[ci-badge]:      https://github.com/shaobo-he/corral/actions/workflows/test.yml/badge.svg?branch=mini-corral-boogie-3.x
