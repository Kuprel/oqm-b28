# Zero density in a neighborhood of a certified point

[Periodic theorem](OpenBracket635.lean) · [Interval theorem](InsetOpen635.lean) · [Uniform ring estimate](CutPinRing.lean) · [Kernel replay](records/below/replay.log) · [Axiom check](records/below/axioms.txt)

Let $p$ be the first zero of the limiting energy per site for the periodic interacting Kitaev chain in [OQM B28](https://openquantumproblems.com/p/B28). The [published point result](../below/README.md) gives $p\le 50000/106383$. The proof here gives

$$
0.460135 < p < \frac{50000}{106383} < 0.47.
$$

In fact, for some $\delta>0$ the density vanishes on the whole closed interval of radius $\delta$ centered at $50000/106383$. The proof supplies no numerical value for $\delta$. It leaves open whether the density stays zero all the way from $p$ to $1/2$.

The [bracket](OpenBracket635.lean) defines the zero set directly in terms of the periodic ground energies. In the other statements [RingZero](InsetLocalRing.lean) abbreviates the same limit condition. The proof uses the [fifteen-site lower bound](../rise/README.md) only for the lower endpoint.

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

At the submitted rational and at $p$ the total ground energy is less than $0.33135$. For every ring of at least 503 sites at the submitted rational, the energy per site is less than $0.000659$. A possibly smaller neighborhood of the same rational has the same uniform bound on total energy.

## Reproduce the proof

Use the B28 project root and the pinned Lean toolchain. Follow the [point verification instructions](../below/README.md#reproduce-the-proof) with an explicit work directory. If the directory is already available from a trusted local build, reuse it and run only the second command.

~~~sh
work=$(mktemp -d)
nice -n 19 lake env python3 -B extensions/below/check.py --work "$work" --jobs 1
nice -n 19 lake env python3 -B extensions/neighborhood/check.py --base below --work "$work"
~~~

For the combined lower and upper result, first run the [lower bound checks](../rise/README.md) and add `--bracket` to the last command. Give `--out` a fresh path to keep the new object files, replay logs and audit. The two steps use separate output directories. The verifier checks the point proof identifier, imports its compiled objects, builds the new modules, replays them through the Lean kernel and checks the printed axiom lists.

For each combined proof, the additional 14 modules replayed successfully. The check verified 99 declarations with no skipped entries. All 24 audited theorems use only the standard Lean axioms.
