# Lean proof at the coupling 100000/212943

[Periodic statement](proof/conclusion/InsetWaveResult.lean) · [Both bounds](InsetWindowBracket.lean) · [Finite rings](proof/finite/RingConsequences.lean) · [Verifier](check.py) · [Axiom checks](records/axioms.txt) · [Replay summary](records/summary.txt)

Let $E_N(\alpha)$ denote the ground energy of the [periodic Majorana Hamiltonian](../../Kitaev/Model.lean) on $N$ sites. On $[0,1/2]$, let $p$ be the smallest $\alpha$ for which $E_N(\alpha)/N\to 0$. The theorem `Theory.KitaevCut.Inset.WindowCertified.ring_bracket` proves

$$
0.460135 < p \le \frac{100000}{212943}=0.4696092381529329\ldots < 0.46961.
$$

In particular $p<0.47$, the quantitative target in [OQM B28](https://openquantumproblems.com/p/B28). The proof of the upper bound uses no hypotheses on the zero set and no external numerical assumptions. The [fifteen-site proof](../rise/README.md) gives the lower bound. The [neighborhood proof](../neighborhood/README.md) also makes the inequality at the rational endpoint strict.

The [version submitted for review](https://github.com/jpbruneton/open_quantum_problems/issues/242) proves the earlier upper bound $50000/106383$. This calculation uses different data. Whether all couplings between $p$ and $1/2$ have zero density remains open.

## What each theorem proves

All theorems in the table use the namespace `Theory.KitaevCut.Inset.WindowCertified`. Write $u=100000/212943$ and $\varepsilon=1/u-2=12943/100000$.

| Theorem | Conclusion |
|---|---|
| `density_zero` | The limiting energy per site at $u$ is zero. |
| `ring_at_point` | For any sequence of ground energies at $u$ on $n+3$ sites, division by $n+3$ gives a sequence converging to zero. |
| `ring_zero_iff` | The limit formulation and the density formulation give exactly the same zero set. |
| `b28_quantitative` | A least zero exists in the limit formulation and satisfies $p\le u<0.46961$. |
| `below_046961` | The density is strictly positive on $[0,p)$. |
| `all_lengths` | At $\varepsilon$ the signed cut ground value is negative and the determinant is nonzero for every number $n$ of free bits. |
| `from_503_sites` | The same result holds on every cut with $n+1\ge503$ sites. |
| `root_bounds` | The largest positive determinant root exceeds $\varepsilon$ at every finite size and its limit is at least $\varepsilon$. |
| `ring_energy`, `energy_from_503` | At $u$, $0<E_N<0.397169$ for $N\ge3$ and $E_N/N<0.00079$ for $N\ge503$. |
| `bracket`, `ring_bracket` | Combining the upper and lower bounds gives the displayed bounds in the density and limit formulations. |

The [joint estimate](../interference/CrossWindow.lean) strengthens the periodic result at $u$ and $p$ to $E_N<0.152468363$ for $N\ge4$.

The two finite-size statements refer to different operators. A cut has a pinned boundary. A periodic ring has the physical boundary term. The estimates for the ring use [reflection of the cut](proof/finite/CutReflection.lean) and a [two-bit comparison](proof/finite/CutShort.lean). A later [boundary interpolation](../neighborhood/CutPinRing.lean) gives the sharper uniform bound $E_N<3u^2/2<0.3308$.

## Why a finite computation controls every length

The [starting series](proof/change/InsetRows43.lean) has 1,115 states. Its residual at radius $1.0125$ is at most $4.562\cdot10^{-9}$. The two auxiliary models for the derivative have 83 states each. The [endpoint identities](proof/conclusion/InsetWaveEndpoints.lean) and the changes of model transfer the two form estimates to the starting series. Each uses a sum of two products, pairing a larger model at one end with a smaller one at the other. There are 525 coordinates for the shared boundary data.

The [two rows](proof/change/InsetBudget43.lean) have zero overlap term. Each satisfies $(1/L+K)^2<4\eta\gamma m/P$ with $K$ the sum of the two changes. The numbers below are exact.

| Radius | $m$ | $P$ | $\eta$ | $\gamma$ | Left change | Right change | $L$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1.01175 | 0.428 | 1.532 | 0.000302 | 0.00432 | 0.000110 | 0.000116 | 1020 |
| 1.0125 | 0.439375 | 1.494 | 0.000425 | 0.00565 | 0.000164 | 0.000170 | 744 |

The first scaled correction is bounded by

$$
32\cdot1020\cdot744\cdot2.415\cdot4.562\cdot10^{-9}
=0.2675441760768<0.268.
$$

The [iteration](../window/InsetWindow.lean) then converges. The [solution of the word equations](proof/conclusion/InsetExactResult.lean) gives zero limiting density. The sign at every size follows from this identity.

## Reproduce the proof

The proof at this coupling generates module names that are distinct even on a case-insensitive file system. The end lemma is written to `InsetEndPositivity.lean` and the other endpoint to `InsetEndpoint.lean`. The generator uses UTF-8 and LF line endings. Use a separate work directory for each version of the verifier.

Build the [pinned project library](../../README.md#verify-the-proofs) first. Run all commands from the B28 project root. Use a 64-bit machine with ample memory, at least 60 GiB of free scratch space, Python 3.11 or later, NumPy and python-flint. The default uses one Lean worker at a time. Increasing `--jobs` increases peak memory use.

~~~sh
work=$(mktemp -d)
nice -n 10 lake env python3 -B extensions/certified/check.py --work "$work" --jobs 1
~~~

To verify the lower endpoint and the strict bound as well, keep that directory and run the following commands. The first three build the lower certificates.

~~~sh
nice -n 10 lake env python3 -B checks/theorem1.py --jobs 1
nice -n 10 lake env python3 -B extensions/floor/check.py --jobs 1
nice -n 10 lake env python3 -B extensions/rise/check.py --jobs 1
nice -n 10 lake env python3 -B extensions/certified/check.py --work "$work" --resume --bracket
nice -n 10 lake env python3 -B extensions/neighborhood/check.py --base certified --work "$work" --bracket
~~~

Use `--resume` only with your own trusted output. It verifies the sources and input files again and reuses completed objects and replay logs. For an independent verification start in a new directory. The two proofs `below` and `certified` share module names. Give each proof its own work directory.

### Smaller checks

* `python3 -B extensions/certified/quick.py` checks the scalar calculations with exact fractions, given the matrix and residual estimates.
* `python3 -B extensions/certified/check.py --sources-only` expands and checks all 3,303 [Lean source files](sources.json).
* `python3 -B extensions/certified/check.py --inputs-only` also reconstructs 872 binary witnesses totaling 26,305,088,445 bytes. The [support code](support.py) prepares 75 files. The [compressed archives](witness.json) provide another 303 directly and the compact data for [494 reconstructed tables](tables.json). Each expanded file has a fixed size and SHA-256 digest.

### Checking the reconstructed inputs separately

The [reconstruction log](records/inputs.log) records a fresh run from the published archive. All 872 binary inputs matched the earlier reconstruction byte for byte. The [combined list of hashes](records/witness.sha256) can also be used with GNU Coreutils. From the repository root use a fresh directory or skip the first two lines if the files are already in `$work/data`.

~~~sh
work=$(mktemp -d)
nice -n 10 python3 -B extensions/certified/check.py --work "$work" --inputs-only
list="$PWD/extensions/certified/records/witness.sha256"
(cd "$work/data" && nice -n 10 sha256sum --check --quiet "$list")
~~~

This checks the files used in the proof. The kernel replay checks the declarations separately.

### Verification record

The [kernel replay](records/full.log) checked 87,906 declaration types in 3,303 modules. The replay excludes 38 compiler-generated recursion helpers and one generated constructor index implementation (`Theory.KitaevCut.Inset.Machine.Storage.Part.ctorIdx._impl`). The separate bracket module added 2 verified declarations with no skipped entries.

The [upper audit](Audit.lean) checks 21 declarations and the [bracket audit](AuditBracket.lean) checks two. All 23 use only `propext`, `Classical.choice` and `Quot.sound`. The full run writes individual logs in `$work/log`. Hashes check input identity. Lean proves the required properties of the supplied values.

