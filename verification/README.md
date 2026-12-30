# Verification records

## The new upper bound

[Research note](../output/pdf/B28-below.pdf) · [Periodic model](../Kitaev/Model.lean) · [Main declaration](../extensions/below/B28Quantitative.lean) · [Upper bound and cuts](../extensions/below/proof/conclusion/InsetWaveResult.lean) · [Bracket](../extensions/below/InsetRidgeBracket.lean)

Follow the [build instructions](../README.md#verify-the-proofs) and the [proof guide](../extensions/below/README.md). The source manifest covers the entire release except itself. The final applications have [twelve axiom reports](../extensions/below/records/axioms.txt) and [three kernel replay records](../extensions/below/records/replay.log). The counts in the latter record refer to those three modules alone. The full verifier also builds and replays the 3,101 modules in the upper certificate's [dependency list](../extensions/below/sources.json), including its own copy of `InsetWaveResult`.

**Without Lean**, the following checks have different scopes.

1. [Exact fractions](../extensions/below/quick.py) check the final scalar inequalities given the estimates in the note. These include the two inverse tests, weighted radius steps, initial error and the entire geometric tail.
2. The [source check](../extensions/below/check.py) expands all 3,101 modules and requires each dependency in the list to appear before use. It compares each file with its expected SHA-256 digest. The separate `--inputs-only` option regenerates the binary inputs. Neither operation checks a Lean proof.
3. The [second certificate](../extensions/strict/README.md) has a [twelve-page argument](../extensions/strict/strict.pdf), [three-part numerical verifier](../extensions/strict/verify.py), [run log](../extensions/strict/verification.log) and two small regression tests. It uses different auxiliary series and radii. Its finite form checks require substantial memory. The regression tests exercise the algorithms on smaller cases.

## Earlier results from version 1.7.0

[Research note](../output/pdf/B28-lean.pdf) · [Main declaration](../extensions/results/B28Bounds.lean) · [Audit and kernel replay](lean438/B28Bounds.log) · [Source manifest](sources.sha256)

### Reproduce the earlier results

Follow the [build instructions](../README.md#verify-the-proofs) from a clean checkout. The manifest covers the proof, generators, certificate data, logs, pinned build inputs and papers. On a Mac the hash command is `shasum -a 256 -c verification/sources.sha256`.

Run `nice -n 19 bash extensions/results/check.sh` with Bash, gzip and a C++17 compiler with 128-bit integer support. The [driver](../extensions/results/check.sh) performs these stages in order.

1. Build the root library, audit declarations and run the negative tests. The [base driver](../checks/theorem1.py) generates the finite proofs and checks the original theorem.
2. Check `floor` and `rise`. The scripts generate candidate factors locally. Lean verifies their entries in batches and audits the final statements. The two external integer checkers use different factors.
3. Build `count`, `depth`, `lift`, `credit`, `band`, `front`, `arc`, `peak`, `field`, `localized`, `twin` and `interval98`. The last stage proves an interval of zeros by controlling every finite cut length.
4. Build `trial`, `precision` and `envelope`. These prove upper bounds on the limiting density. The second stage checks all 1,048,576 entries at a coupling below 0.47.
5. Build `finite`, `long`, `wide`, `scale`, `step`, `large`, `nine`, `cut138` and `cut144` for the two finite sign tests.
6. Compile [B28Return](../extensions/results/B28Return.lean) and [B28Bounds](../extensions/results/B28Bounds.lean), check the axiom dependencies and replay both modules.

The full build can take days on one worker. The original proof alone used about 19 CPU-hours and up to 18 GiB for a single process. The newer packed proofs and cached libraries require additional memory and tens of gigabytes of disk. Set `JOBS=2` or higher only if resources permit. The largest trial uses one worker regardless. After all the prerequisite checks have run locally on these sources, the final stage can be repeated with

~~~sh
nice -n 19 bash extensions/results/check.sh --assemble
~~~

Lean accepts only the three standard axioms in the audits. The kernel replays check proof declarations again in a fresh environment. The logs identify generated unsafe or partial compiler helpers outside the replay. No trust in a numerical optimizer or an external arithmetic calculation is needed for the main theorem.

## Independent arithmetic

These commands use no Lean installation. They give a second check of the numerical inputs. They do not reprove the transfer from those inputs to the limiting density.

~~~sh
nice -n 19 bash extensions/rise/check.sh "$PWD"
nice -n 19 python3 -B extensions/interval98/verify.py --jobs 1
nice -n 19 python3 -B extensions/precision/verify.py
~~~

Expect both new endpoints with unit local margin, all 2,404 final matrix tests and the strict bound $195/10^{24}$, respectively. For the complete sequence of new arithmetic checks, including those three, run

~~~sh
nice -n 19 bash extensions/results/integers.sh
~~~

The [release arithmetic checks](lean438/ReleaseChecks.log) ran in groups on the files in this version. A [separate replay](lean438/FinalReplay.log) checks the final declarations for the density interval, trials, cuts and transition criterion. The exact logs, Lean statements and kernel replay logs below are separate records. The numbers of replayed declarations refer to the individual checks. Adding them can count shared modules more than once.

## Positive density through 0.460135

A [second witness](../extensions/rise/README.md) covers $[0.46013,0.460135]$. The [log](../extensions/rise/verification.log) records the two exact matrix tests and a lower bound on their row slack. The three numbered pieces of the new certificate form a single gzip stream. The [Lean proof](../extensions/rise/RiseTotal.lean) checks a pair of Gram inequalities and combines them with the previous estimates. The [replay log](lean438/Rise.log) records four axiom audits and 37,542 declarations in 75 modules.

## Positive density through 0.46013

The [new endpoint](../extensions/floor/README.md) uses the witness for $0.4601$ with an adjusted boundary. The [Lean log](lean438/Floor.log) records all 32 groups of rows, the axiom audits for the four conclusions and the kernel replay of 16,474 declarations across 38 modules. The [independent calculation](../extensions/floor/verification.log) records the slack bound for a separately rounded boundary.

## Periodic amplitude formula

The [exact formula and comparison criterion](../extensions/single/README.md) use only the finite ring results. The [five-module replay](lean438/RingSingle.log) checks 102 declarations and records the axiom audit for 39 results. Run `nice -n 19 lake env python3 -B extensions/single/check.py` after building `Kitaev.PeriodicDoublet`.

## Zero density at all lengths

The [two-page note](../extensions/credit/credit.pdf) explains the additional
terms saved at an empty run. The [endpoint proof](../extensions/credit/README.md)
at $0.078$ and the [uniform proof](../extensions/band/README.md) on
$[0.071,0.078]$ each cover every length. Each independent check includes 801
norms, 10,322 pairs of counts, 160,200 initial bounds and reconstruction of
all 1,640,000 table entries. The endpoint proves a squared-charge bound of
$1/200$. The uniform proof gives $1/500$. The [separate calculation](../extensions/front/README.md)
at $0.084$ uses an 18-dimensional word space and proves the bound
$1/7000$ at every length. The [interpolation](../extensions/arc/README.md)
extends this estimate to $[0.078,0.084]$. A [sharper count](../extensions/peak/README.md)
and a 28-dimensional word space extend the estimate through $0.090$.
Five-bit boundary matrices improve the [corrected flip cost](../extensions/field/README.md) through $0.092$.
The [local variation estimate](../extensions/localized/README.md) extends the bound through $0.094$.
A [second boundary correction](../extensions/twin/README.md) extends the bound through $0.096$.
The [common energy estimate](../extensions/interval98/README.md) extends the bound through $0.098$.
This gives $p\le500/1049<0.47664443$ and zero density throughout $[500/1049,1/2]$.

| Parameter | Exact matrix checks | Lean axiom audit | Kernel replay |
| --- | --- | --- | --- |
| $0.078$ | [996 tests](lean438/CreditBracketExact.log) | [7 theorems](lean438/CreditBracket.log) | [291 modules, 4,808 declarations](lean438/CreditBracketReplay.log) |
| $[0.071,0.078]$ | [2,612 tests](lean438/BandBracketExact.log) | [7 theorems](lean438/BandBracket.log) | [282 modules, 5,701 declarations](lean438/BandBracketReplay.log) |
| $0.084$ | [996 tests](lean438/FrontBracketExact.log) | [7 theorems](lean438/FrontBracket.log) | [294 modules, 4,734 declarations](lean438/FrontBracketReplay.log) |
| $[0.078,0.084]$ | [3,160 tests](lean438/ArcBracketExact.log) | [7 theorems](lean438/ArcBracket.log) | [80 modules, 5,517 declarations](lean438/ArcBracketReplay.log) |
| $[0.084,0.090]$ | [2,404 tests](lean438/PeakBracketExact.log) | [10 theorems](lean438/PeakBracket.log) | [364 modules, 8,279 declarations](lean438/PeakBracketReplay.log) |
| $[0.090,0.092]$ | [2,404 tests](lean438/FieldBracketExact.log) | [13 theorems](lean438/FieldBracket.log) | [378 modules](lean438/FieldBracketReplay.log) |
| $[0.092,0.094]$ | [2,404 tests](lean438/LocalizedBracketExact.log) | [12 theorems](lean438/LocalizedBracket.log) | [328 modules, 5,547 declarations](lean438/LocalizedBracketReplay.log) |
| $[0.094,0.096]$ | [2,404 tests](lean438/TwinBracketExact.log) | [17 theorems](lean438/TwinBracket.log) | [371 modules, 7,034 declarations](lean438/TwinBracketReplay.log) |
| $[0.096,0.098]$ | [2,404 tests](lean438/Interval98BracketExact.log) | [17 theorems](lean438/Interval98Bracket.log) | [339 modules, 6,175 declarations](lean438/Interval98BracketReplay.log) |

## Upper bounds on the limiting energy density

The [trial calculation](../extensions/trial/README.md) checks 65,536 entries across two
Gram matrices and two residual matrices. The Lean proof passes the resulting
inequalities to infinite volume. Four compiler-generated helpers for recursive
definitions and constructor indices lie outside the kernel replay.
The [1,024-dimensional trial](../extensions/precision/README.md) checks all
1,048,576 entries at the same parameter. Its replay excludes one generated
recursion helper.
The [bound after a zero](../extensions/envelope/README.md) combines 17
smaller witnesses with the two-coupling inequality.

| Result | Independent integer check | Lean axiom audit | Kernel replay |
| --- | --- | --- | --- |
| $e(50000/106383)<1.95\cdot10^{-22}$ | [1,024-dimensional trial](lean438/PrecisionBoundExact.log) | [5 theorems](lean438/PrecisionBound.log) | [120 modules, 406 declarations](lean438/PrecisionBoundReplay.log) |
| $e(50000/106383)<2.27\cdot10^{-16}$ | [256-dimensional trial](lean438/TrialBoundExact.log) | [6 theorems](lean438/TrialBound.log) | [7 modules, 279 declarations](lean438/TrialBoundReplay.log) |
| $e(x)<1.49645\cdot10^{-6}$ on $[p,1/2]$ | [17 trials and coverage](lean438/EnvelopeBoundExact.log) | [5 theorems](lean438/EnvelopeBound.log) | [19 modules, 313 declarations](lean438/EnvelopeBoundReplay.log) |

## The finite estimates through 2,662 sites

The [strongest 503-site result](../extensions/cut144/Cut144.lean) uses the estimate at $0.144$. The [2,662-site test](../extensions/nine/Nine047.lean) uses a bound at $0.126$. Here are the checks for these tests and the immediately preceding 503-site estimate.

| Stage | Arithmetic | Axiom audit | Replay |
| --- | --- | --- | --- |
| Cut144 | [Integer checks](lean438/Cut144Exact.log) | [Statement](lean438/Cut144.log) | [Kernel](lean438/Cut144Replay.log) |
| Cut138 | [Integer checks](lean438/Cut138Exact.log) | [Statement](lean438/Cut138.log) | [Kernel](lean438/Cut138Replay.log) |
| Nine047 | [Integer checks](lean438/Nine047Exact.log) | [Statement](lean438/Nine047.log) | [Kernel](lean438/Nine047Replay.log) |
| Large047 | [Integer checks](lean438/Large047Exact.log) | [Statement](lean438/Large047.log) | [Kernel](lean438/Large047Replay.log) |
| Step047 | [Integer checks](lean438/Step047Exact.log) | [Statement](lean438/Step047.log) | [Kernel](lean438/Step047Replay.log) |
| Scale047 | [Integer checks](lean438/Scale047Exact.log) | [Statement](lean438/Scale047.log) | [Kernel](lean438/Scale047Replay.log) |
| Wide047 | [Integer checks](lean438/Wide047Exact.log) | [Statement](lean438/Wide047.log) | [Kernel](lean438/Wide047Replay.log) |
| Long047 | [Integer checks](lean438/Long047Exact.log) | [Statement](lean438/Long047.log) | [Kernel](lean438/Long047Replay.log) |
| Finite047 | [Integer checks](lean438/Finite047Exact.log) | [Statement](lean438/Finite047.log) | [Kernel](lean438/Finite047Replay.log) |

## A separate coordinate for the noise estimate

The [latest certificate](../extensions/lift/README.md) proves
$0.4601+2\cdot10^{-28}<p\le50000/103553<0.482845$ and zero density
throughout $[50000/103553,1/2]$. The [two-page note](../extensions/lift/lift.pdf)
also explains the separate finite calculation through 148 sites at $0.47$.

* The [Lean audit](lean438/Lift.log) reports 11 theorems. They include
  the estimate for every length, the first-zero bracket and the finite
  root tests. All use only `propext`, `Classical.choice` and `Quot.sound`.
* The [kernel replay](lean438/LiftReplay.log) checked all 1,482 declarations
  in the 236 additional modules from their direct imports. There were no
  unsafe or partial entries.
* The [independent checks](lean438/LiftExact.log) cover the 1,622
  matrix inequalities, the interpolation, 801 norms, 10,322 count pairs,
  160,200 initial inequalities, 20 doublings and the infinite tail.
  Reconstruction matched all 1,640,000 entries. All six tests passed.

## Normalized cut weights

The [previous certificate](../extensions/depth/README.md) proves
$0.4601+2\cdot10^{-28}<p\le5000/10353<0.482952$ and zero density throughout
$[5000/10353,1/2]$. The [two-page note](../extensions/depth/depth.pdf)
explains the normalization correction and its two rational tests.

* The [Lean audit](lean438/Depth.log) reports nine theorems, including
  the lower bound on the signed square for every length, the joined
  interval, the exact cutoff for finite roots and the combined bound on $p$.
  All nine use only `propext`, `Classical.choice` and `Quot.sound`.
  The four matrix assemblies produced large-exponent simplification
  warnings and passed the kernel checks.
* The [separate kernel replay](lean438/DepthReplay.log) checked 8,188
  declarations in 542 modules from their direct imports. There were no
  unsafe or partial entries.
* The [independent exact checks](lean438/DepthExact.log) cover 2,112
  matrix inequalities, both interpolation intervals, 320,400 pairs of
  counts and columns, 40 doublings and the infinite tails. Reconstruction
  matched all 3,280,000 entries. All 12 regression tests passed.

## Counting empty runs

The [count proof](../extensions/count/README.md) extends the interval to
$[250/517,1/2]$ and proves $0.4601+2\cdot10^{-28}<p\le250/517<0.48356$.
The [two-page supplement](../extensions/count/count.pdf) explains how
the exact counts and the cubic criterion enter the proof. The earlier
interval and gap results are recorded separately below.

* The [Lean audit](lean438/Count.log) reports 16 theorems, including the two
  square bounds, the joined interval, the finite root tests and the first-zero
  bracket. All use only `propext`, `Classical.choice` and `Quot.sound`.
  The final Lean 4.38.0-rc2 build reused 454 checked modules and compiled
  the four concluding files. A separate clean build of all 458 modules
  reproduced the four concluding audit reports byte for byte.
  Lean reported large-exponent simplification
  warnings in the four generated matrix assemblies. All four passed.
* The [kernel replay](lean438/CountReplay.log) checks all 458 modules
  in fresh environments with their direct imports. It verifies 5,786
  declarations and reports no unsafe or partial entries.
* The [exact arithmetic checks](lean438/CountExact.log) cover 1,464 matrix
  inequalities, both interpolation ranges, 320,400 count and column pairs,
  and 34 doublings. Both table sets were reconstructed from the rational
  parameters. All 2,800,000 entries matched and all 11 regression tests passed.

## Extended interval of zero density

The [additional proof](../extensions/interval/README.md) gives
$0.4601+2\cdot10^{-28}<p\le125/258<0.4845$ and zero density on
$[125/258,1/2]$. The uniform gap conclusion still starts at $500/1031$.
The [two-page note](../extensions/interval/interval.pdf) explains the changes.

This run is separate from the 813 steps below. All 172 added modules passed
with Lean 4.38.0-rc2. A repeat build verified the cached outputs of 169 modules
and recompiled the three concluding modules with identical audit reports.
A separate clean build of all 172 modules also reproduced those reports byte for byte.

* The [axiom audit](lean438/Interval.log) checks ten theorems, including the
  new square bound, the first-zero bracket and the finite root tests.
  Only `propext`, `Classical.choice` and `Quot.sound` occur.
* The [second kernel pass](lean438/IntervalReplay.log) replayed each module
  against its direct imports. It checked 2,613 declarations across 172 modules
  with no unsafe or partial entries.
* The [independent checks](lean438/IntervalExact.log) cover 977 matrix
  inequalities, the interpolation and every doubling. All 1,000,000 table
  entries were reproduced. All seven negative tests passed.

## Lean 4.38.0-rc2 verification of the base library

All 176 library modules compiled. The [full axiom audit](lean438/Audit.log)
checked 8,672 declarations and reports the dependencies of 117 named results.
The [full library replay](lean438/Replay.log) verified 8,633 distinct declarations
in the kernel, including all 117 named theorems. Three auxiliary lemmas were
generated twice and checked once each. The log lists the 36 unsafe or partial
compiler helpers outside kernel replay.
The complete certificate driver passed all 813 steps, including
[Theorem 1](lean438/Theorem1.log) and the [limiting-root estimate](lean438/RootLimit.log).
The final command used `--resume` to check the input and output hashes before
reusing completed work. It compiled the concluding statements again.
The audits allow only `propext`, `Classical.choice` and `Quot.sound`.

The spin certificates give a positive lower bound through
[0.46001](lean438/Bound46001.log) and [0.4601](lean438/Bound46010.log).
The supplementary intervals through [0.46004](lean438/Bound46004.log)
and [0.4586](lean438/Ten.log) also passed. Lean compiled the ten-site
witness directly with its kernel checks enabled. This took about 8½ hours
on one thread and is independent of the main certificate run.
Combining the bound at $0.4601$ with the two-coupling inequality gives
$0.4601+2\cdot 10^{-28}<p\le 1/(2+a)\le 500/1031$ for the first zero $p$
and the limiting smallest positive determinant root $a$.

The [first-root and cubic estimates](lean438/CutRoots.log), the
[transition criteria](lean438/Transitions.log) and the
[two-coupling estimates](lean438/Modulus.log) passed the axiom check in
[ProofAudit.lean](../checks/ProofAudit.lean). Each log gives the Lean build
and the exact theorem statements. A [second kernel pass](lean438/ReplayExtension.log)
verified all 62 named theorems and checked 4,319 declarations across 100 modules.
Twenty-four compiler-generated unsafe recursion helpers lie outside this replay.

The upper run passed all 212 steps. It covers the [upper bound](lean438/Upper.log),
the [density after a zero](lean438/Return.log) and the [estimates from one
finite determinant](lean438/FiniteReturn.log). The last record includes
an axiom audit of eight theorems and kernel replay of all 16 declarations
in that module. The gap run passed all 403 steps, including the
[original gap](lean438/Gap.log) and the [stronger gap bounds](lean438/SharpGap.log). Both counts include the shared
`ProofAudit` module.
See the [gap proof](../extensions/gap/README.md) for the eight cutoffs and
the improved exponential rate.

The [finite determinant tests](../extensions/roots/README.md) include separate
instructions for auditing the 24 new theorems. An [integer calculation](../extensions/roots/finite.log)
checks positive root counts for zero through ten free bits. This finite
calculation is independent of the Lean proofs.

To replay the general estimates and their dependencies, run

```sh
lake build Kitaev.Cut.Transitions Kitaev.Modulus Kitaev.Gap.FiniteWindow
lake env lean -j1 --run checks/Replay.lean --extension
```

For a second kernel pass on a single generated module, start from its direct
imports. For example, after the [gap run](../extensions/gap/README.md#reproduce-the-checks),
use the following command to check `SharpGap` again.

```sh
lake env bash -c 'LEAN_PATH="$PWD/.lake/theorem1/out:$LEAN_PATH" lean -j1 --run checks/Replay.lean --module SharpGap'
```

## Submitted Lean verification records

The root library, the [lower bound](../checks/spin/README.md), the [upper bound](../checks/cut/README.md) and the [gap](../checks/gap/README.md) were compiled before the local Lean 4.38 port. The records below document the earlier run. Each audit allows only `propext`, `Classical.choice` and `Quot.sound`. The statements printed below an audit are the types reported by Lean.

| Record | Result | How to reproduce |
| --- | --- | --- |
| [Theorem1](Theorem1.log) | [Theorem 1](../checks/Theorem1.lean) with all its parts. | `lake env python3 -B checks/theorem1.py --jobs 3` after `lake build` |
| [Lower](Lower.log) | Positive density on $[0,0.4601]$, and on $[0,0.46001]$ and $[0,0.46004]$ with fourteen sites. | Add `--only lower`. |
| [Upper](Upper.log) | Theorem B and zero density on $[500/1031,1/2]$. | Add `--only upper`. |
| [Gap](Gap.log) | Theorem C, the bounds on the number of runs for rings, Theorem 5, and Theorem 8 on $[500/1031,1/2)$. | Add `--only gap`. |
| [Audit](Audit.log) | The root library: 8,264 declarations in 159 modules. It includes the general parts of the upper bound and of the gap, the spin identities and the smaller lower-bound certificates through $0.4584$. | `lake env lean -j1 checks/Audit.lean` after `lake build` |
| [Negative](Negative.log) | Lean rejects altered witnesses. The three parts run their own tests of this kind. | `lake env lean -j1 checks/Negative.lean` |
| [Replay](Replay.log) | A second pass of the kernel over the root library, starting with Mathlib, over all generated modules of the upper bound and of the gap and over the files that join the results. | `lake env lean --run checks/Replay.lean`, then `leanchecker` for each module |
| [Ten](Ten.log) | The optional ten-site witness extends positivity through $0.4586$. | Run the [separate ten-site test](../checks/spin/README.md#supplementary-intervals). |

The fifteen-site calculation goes from $0.4584$ directly to $0.459$ and from $0.46001$ directly to $0.4601$. The ten-site interval through $0.4586$ and the fourteen-site interval through $0.46004$ overlap these steps.

## Integer checks

| Record | Inputs and calculation |
| --- | --- |
| [PaperInteger](PaperInteger.log) | `python3 -B checks/spin/verify.py --paper` repeats the matrix tests on $[0,0.46]$. The last certificate extends slightly past the endpoint. |
| [SpinChain](SpinChain.log) | `python3 -B checks/spin/verify.py --through 46010` repeats the matrix tests on $[0,0.4601]$. |
| [ReducedReference](ReducedReference.log) | Reduced matrices from `python3 -B checks/spin/verify.py --python --paper`. Unbounded integer arithmetic confirms the same inequalities with a different Gram scale and row slacks. This record is from version 1.2.0. The certificates have not changed since. |
| [SpinRegression](SpinRegression.log) | `python3 -B checks/spin/test_block.py` tests corrupted inputs, compares reduced and full matrices and checks the sign of the periodic bond. |
| [SpinInteger](SpinInteger.log) | `python3 -B checks/spin/check.py` checks the full spin-word files, including the alternative eleven-site file. Then `python3 -B checks/spin/make_lean.py --check` compares the four-, six-, seven-, nine- and ten-site Lean sources byte for byte. |
| [Integer](Integer.log) | `python3 -B checks/kitaev/make_lean.py --check` checks the two original certificates and regenerates their Lean files in memory. |
| [CutInteger](CutInteger.log) | `python3 -B checks/cut/verify.py` checks all certificates and tables of the upper bound. |
| [GapInteger](GapInteger.log) | `python3 -B checks/gap/verify.py` checks all certificates and tables of the gap. |
| [CutGapRegression](CutGapRegression.log) | `python3 -B checks/test_verify.py` changes one number at a time and confirms that both programs reject the result. |

The integer checks and the Lean proof use different Gram constructions. A proof of strict positivity uses the matrix inequalities, independently of the optimizer or the arithmetic used to propose a factor.
