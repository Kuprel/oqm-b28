# Neighborhoods of zero density and a strict upper bound

[Strict bracket](OpenBracket43.lean) · [Neighborhood](InsetOpen43.lean) · [Finite-ring test](CutPinRing.lean) · [Kernel replay](records/certified/replay.log) · [Axioms](records/certified/axioms.txt)

For the periodic Kitaev chain in [OQM B28](https://openquantumproblems.com/p/B28), let $p$ be the least coupling in $[0,1/2]$ where the limiting ground energy per site vanishes. The [proof at one coupling](../certified/README.md) bounds $p$ above by $100000/212943$. Extending that proof to a neighborhood gives the strict bounds

$$
0.460135 < p < \frac{100000}{212943} < 0.46961 < 0.47.
$$

There is a $\delta>0$ such that $e(\alpha)=0$ for $|\alpha-100000/212943|\le\delta$. The argument supplies no numerical value of $\delta$. Whether the density remains zero all the way from $p$ to $1/2$ is still open.

The [bracket](OpenBracket43.lean) defines the zero set using the periodic ground energies. The other theorems use [RingZero](InsetLocalRing.lean) to abbreviate the same limit condition. They use the [fifteen-site proof](../rise/README.md) only for the lower bound.

An [independent application](InsetOpen635.lean) at the [earlier point](../below/README.md) gives zero density on some neighborhood of $50000/106383$. Its [strict bracket](OpenBracket635.lean), [kernel replay](records/below/replay.log) and [axiom checks](records/below/axioms.txt) use the same analytic argument with different matrix estimates. The [submitted version](https://github.com/jpbruneton/open_quantum_problems/issues/242) established the non-strict inequality at that rational point.

## Why an interval follows

The point proof uses a seed $W$, a charge parameter $\varepsilon=1/\alpha-2$, and an inverse estimate at each of two radii. Perturb the parameter by $t$ and the constant coefficient of the seed by $t/2$. The derivative of the charge has a norm that grows with word length. A continuity argument for bounded operators alone would miss this term.

1. [Charge margin](InsetLocalMargin.lean). A strict excess in the radius absorbs the factor of word length in the squared charge norm.
2. [End terms](InsetLocalSegment.lean) and [cancellation](InsetLocalCharge.lean). In the quadratic form of the multiplier, the terms in the shared middle cancel. The change in the pairing of the remaining end terms is at most $M|t|\|u\|_r^2$ for one finite $M$ independent of the support of $u$.
3. [Polynomial identities](InsetLocalAlgebra.lean) and [norm bounds](InsetLocalVariation.lean). The bounded part of the derivative changes by a polynomial of degree at most two. The residual has degree at most three. Each coefficient has a finite norm, giving continuous upper bounds at zero.
4. [Even and odd forms](InsetLocalEven.lean). Add the charge variation to the auxiliary derivative. This lowers the form constant by $M|t|$ and increases the derivative error by a quantity tending to zero. The odd estimate survives the decrease in the form constant.
5. [Both radii](InsetLocalWindow.lean) and [existence](InsetLocalExistence.lean). The scalar inequalities have strict slack at zero. The product estimate holds on $0.08\le\varepsilon\le0.13$, so all hypotheses of the existing existence theorem persist for small $t$ of either sign. [Changing variables](InsetLocalZero.lean) gives the stated interval and the strict inequality for $p$.

## A finite test using the physical ring

For every $0<\alpha<1/2$ the following equivalence holds.

$$
e(\alpha)=0 \quad\Longleftrightarrow\quad E_N(\alpha)<3\alpha^2/2\quad\text{for every }N\ge3.
$$

Thus a single ring with $E_N(\alpha)\ge 3\alpha^2/2$ proves positive density. The ground energy on every finite ring is strictly positive at these interior couplings.

For the forward direction, put $n=N-1$. The signed charge $D_n$ has a negative signed ground value. Interpolate $D_n+tT_n$ for $0\le t\le 1$, where $T_n$ is the first end flip. The square retains nonpositive off-diagonal entries and a connected graph. At $t=1$ the anticommutator with $T_n$ gives a positive signed value. Hence there is a [zero along the path](CutPin.lean). On its unit eigenvector the squared norm of the unpinned charge $D_n+T_n+L_n$ is $1+(1-t)^2<2$ because the two end operators anticommute and square to one. Closing the ring costs at most $\alpha^2/2$, giving the strict bound. The reverse direction follows by dividing by $N$ and taking the limit. See [restored_iff and positive_iff](CutPinRing.lean).

At $100000/212943$ and at $p$, this argument gives total energy less than $0.3308$. The estimate holds on a possibly smaller neighborhood of $100000/212943$ as well. For every $N\ge503$ in that neighborhood, $E_N/N<0.000658$. A separate [open-chain witness](../surface/README.md) improves the bound at every zero to $E_N\le\alpha^2$. In particular, $E_N/N<0.000438436$ for $N\ge503$ at $p$ and at $100000/212943$.

## Reproduce the proof

Use the B28 project root and the pinned Lean toolchain. Follow the [point verification instructions](../certified/README.md#reproduce-the-proof) with an explicit work directory. If the directory is already available from a trusted local build, reuse it and run only the second command.

~~~sh
work=$(mktemp -d)
nice -n 10 lake env python3 -B extensions/certified/check.py --work "$work" --jobs 1
nice -n 10 lake env python3 -B extensions/neighborhood/check.py --base certified --work "$work"
~~~

For the combined lower and upper result, first run the [lower bound checks](../rise/README.md) and add `--bracket` to the last command. Give `--out` a fresh path to keep the new object files, replay logs and audit. The two steps use separate output directories. The verifier checks the point proof identifier, imports its compiled objects, builds the new modules, replays them through the Lean kernel and checks the printed axiom lists.

To check the earlier application use `below` in place of `certified` in both commands. Use a separate work directory for each proof because they define some of the same Lean module names.

For each combined proof, the additional 14 modules replayed successfully. The check verified 99 declarations with no skipped entries. All 24 audited theorems use only the standard Lean axioms.
