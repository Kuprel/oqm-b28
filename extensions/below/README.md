# A Lean proof that the first zero is below 0.47

[Note](../../output/pdf/B28-below.pdf) · [Periodic formulation](B28Quantitative.lean) · [Upper bound and all lengths](proof/conclusion/InsetWaveResult.lean) · [Two-sided bound](InsetRidgeBracket.lean) · [Axiom check](records/axioms.txt) · [Verifier](check.py)

Let $p$ be the least zero of the periodic energy density $e$ on $[0,1/2]$. The theorem `Theory.KitaevCut.Inset.StrictPoint.bracket` proves

$$
0.460135 < p \leq \frac{50000}{106383} = 0.469999906000018799996\ldots < 0.47.
$$

The gap between the rational upper bound and $47/100$ is exactly $1/10638300$. The argument proves $e(50000/106383)=0$ and uses the [lower estimate](../rise/README.md). It requires no assumption that the zeros form an interval. Positive density between the first zero and a later zero remains possible.

## What the theorem checks

All statements below belong to `Theory.KitaevCut.Inset.StrictPoint`. The cut parameter is $\varepsilon=1/\alpha-2=12766/100000$ at the certified point.

| Lean theorem | Conclusion |
|---|---|
| `density_zero` | The periodic energy density is exactly zero at this point. |
| `all_lengths` | For every $n$ the signed ground eigenvalue is negative and the cut determinant is nonzero. |
| `from_503_sites` | The same conclusion holds for $n\ge 502$ free bits, or $n+1\ge 503$ cut sites. |
| `root_bounds` | The largest positive determinant root at every finite size is strictly above $0.12766$. Its limit is at least $0.12766$. |
| `below_047` | A least zero exists, is bounded above as stated and has strictly positive density to its left in $[0,1/2]$. |
| `bracket` | The preceding conclusion also includes the strict lower bound $0.460135$. |

The [periodic formulation](B28Quantitative.lean) uses the [ground-energy predicate](../../Kitaev/Model.lean) directly. `Theory.B28.ring_zero_iff` identifies the two zero sets. `Theory.B28.quantitative` gives the upper bound and `Theory.B28.finite_ring` bounds the strictly positive ground energy at the rational point by $0.665$ for every ring of at least three sites.

## Why a finite certificate gives an all-length result

A [635-state series](proof/stock/InsetStrictPoint.lean) gives an approximate solution of the word equations. The [residual estimate](proof/stock/InsetStrictStoreComplete.lean) is $5.938\cdot 10^{-9}$ at radius $1.0125$. The convergence proof rounds it up to $5.94\cdot 10^{-9}$. Two 83-state models provide derivative estimates. The [change estimates](proof/change/InsetStrictGainPoint.lean) transfer the estimates to the same 635-state series used for the residual.

The [two-product decomposition](proof/bridge/InsetBridgeSplit.lean) separates the tests at the ends of a word. It pairs one large state space with the smaller basis at the other end. The smaller dimensions are 26 and 38. The enlarged dimensions are 270 and 278. The [boundary estimate](proof/line/InsetLineEstimate.lean) combines the resulting inequalities. The [realization identities](proof/conclusion/InsetWaveEndpoints.lean) identify both finite models with the operators in those inequalities. These steps use checked integer inequalities, including bounds for the errors in the proposed matrix factors.

The two inverse bounds are 880 at radius $1.01175$ and 660 at radius $1.0125$. With product constant $2.415$ the [Newton estimate](proof/change/InsetStrictBudget.lean) is

$$
32\cdot 880\cdot 660\cdot 2.415\cdot 5.94\cdot 10^{-9}
=0.26661229056 < 0.268.
$$

[Newton convergence](../window/InsetWindow.lean) supplies an exact solution. The [last step](proof/conclusion/InsetExactResult.lean) deduces zero density and the sign for arbitrary $n$. There is no extrapolation from a finite list of lengths.

## Reproduce the proof

To check the sources without a Lean build, run `python -B extensions/below/check.py --sources-only` from the repository root with Python 3.11 or later. This also works with CRLF checkouts. The generator writes UTF-8 with LF endings and keeps `InsetEndPositivity` distinct from `InsetEndpoint` on case-insensitive file systems. Use a fresh work directory after changing verifier versions. The [regression tests](test_sources.py) run with `python -B extensions/below/test_sources.py`.

Run from the B28 root after [building the pinned Lean library](../../README.md#verify-the-proofs). The verifier uses Python 3.11 or later, NumPy and python-flint. The data preparation was tested with Python 3.12.3, NumPy 2.5.4 and python-flint 0.9.0. Use a 64-bit system with ample memory and about 50 GiB of free temporary space.

~~~sh
nice -n 19 lake env python3 -B extensions/below/check.py --jobs 1
~~~

The default run unpacks the witnesses, verifies the contents, builds the upper bound and the direct periodic formulation, checks their axioms and runs the [kernel replay](../../checks/Replay.lean) on every module in the extension dependency list. Each Lean process runs with a single worker. Increase `--jobs` only when memory permits. The scratch directory is temporary by default.

To check the lower endpoint too, first build the [fifteen-site certificates](../rise/README.md) and pass `--bracket`. These commands retain the output in a new directory.

~~~sh
nice -n 19 lake env python3 -B checks/theorem1.py --jobs 3
nice -n 19 lake env python3 -B extensions/floor/check.py --jobs 3
nice -n 19 lake env python3 -B extensions/rise/check.py --jobs 3
work=$(mktemp -d)
nice -n 19 lake env python3 -B extensions/below/check.py --work "$work" --bracket
~~~

Use `--resume --work "$work"` only with a trusted local directory from this run. The verifier rechecks source and witness hashes but reuses completed object files and replay records. Use a new directory for an independent check.

## Checks without Lean

From the project root, run `python3 -B extensions/below/quick.py` to check the scalar inequalities of the [note](../../output/pdf/B28-below.pdf) given the residual, product and matrix bounds. Use `python3 -B extensions/below/check.py --sources-only` for expansion and source hashes. Both checks use only the standard library. The [second certificate](../strict/README.md) includes numerical verifiers for a different choice of radii at the same coupling.

## Inspect the inputs

[The module list](sources.json) gives the source and SHA-256 hash for each of 3,101 modules in dependency order. The [proof](proof/) contains the mathematical arguments. The [batches](batches/) contain repetitive Lean declarations, separated by module headings. [Preparation](prepare.py) also copies existing sources and specializes the coefficient and dyadic formulas. `--sources-only` checks these files without building Lean.

[The archive list](witness.json) records the hashes of compressed chunks and their expanded contents. [Integer matrix operations](tables.py) regenerate 494 large tables from compact witnesses. [The table list](tables.json) fixes their lengths and hashes. The resulting 872 binary inputs occupy 23,285,618,663 bytes. `--inputs-only` verifies the files and stops before Lean. Hashes check reproducibility. The mathematical conclusions depend on Lean checking the supplied values.

The [upper audit](Audit.lean) and [bracket audit](AuditBracket.lean) print dependencies on axioms. All twelve checks list only `propext`, `Classical.choice` and `Quot.sound`.


The [replay record](records/replay.log) covers the three concluding modules. The full verifier writes an individual log for every module under `log/` in its work directory. Pass `--work` to retain the logs.

The [kernel replay](records/full.log) checked 74,498 declaration types in 3,101 modules. The replay excludes 35 compiler-generated recursion helpers and one generated constructor index implementation (`Theory.KitaevCut.Inset.Machine.StrictStorage.Part.ctorIdx._impl`). The two concluding modules added 6 verified declarations with no skipped entries.

For this branch the verifier used the module name `InsetEndPositivity` to avoid a filename collision on case-insensitive systems. The verification rebuilt and replayed the 1,509 modules affected by the rename. It reused the fresh results for 1,592 modules after checking that their sources and all their prerequisites were identical. The two runs gave identical declaration totals and axiom lists.
