# How many different mark counts would have to fail?

[Integer test](CrowdingReturn.lean) · [Coefficient count](CrowdingCount.lean) · [Curvature](CrowdingCurvature.lean) · [Kernel replay](records/replay.log)

The [grid result](../cascade/README.md) counts coupling values. Here we count distinct **integer coefficients**, allowing the walk length $k$ to grow at each fixed cut. Several coupling values might initially point to the same coefficient. The proof bounds how far apart two such coupling values can be.

## Statement

Take a cut with $n$ free bits. The two walks have length $k$ each, one starting at a singleton summed over singleton choices, the other at the empty configuration. Both ends are free. Write $Z_i$ for the number of pairs with a total of $i$ marks. Let $A_i$ and $B_i$ count the same pairs with one forward mark distinguished on the singleton walk and on the empty walk, respectively. See the [walk rules](../accum/README.md) and [formal polynomials](../drift/DriftCounts.lean).

Fix an integer $m\ge0$. Put $d=m\lfloor\log_2(n+1)\rfloor$. Count the violations

$$
 L_{n,k}=\#\{0\le i\le 2k:B_i>A_i+dZ_i\}.
$$

[Crowding.necessary](CrowdingReturn.lean) proves that if the energy density becomes positive again after the first zero, then for **every sufficiently large** $n$ there exists a finite positive integer $B$ such that for **all sufficiently large** $k$,

$$
 k\le B\,L_{n,k}^2\left(1+\lfloor\log_2 k\rfloor\right).
$$

Thus one would need at least a constant times $\sqrt{k/\log k}$ distinct violations. Both the constant and the threshold on $k$ can depend on $n$.

Conversely, [Crowding.single](CrowdingReturn.lean) gives a sufficient integer test. For some fixed $m$, at arbitrarily large cuts $n$, show that for every integer $B\ge0$ there are arbitrarily large $k$ with the reverse strict inequality. For example, allowing up to $k^{0.49}$ exceptional indices at each tested length would suffice. Establishing such a test at unbounded cuts and lengths remains open.

## Proof

Write $A,B,Z$ for the generating polynomials in the mark weight $t$, using $B$ here for the empty-start polynomial. Let $\lambda(t)$ be the largest eigenvalue of the [walk matrix](../pinrow/PinRowWalk.lean). Suppose the density returns to a positive value.

1. At each sufficiently large cut there is an [open interval](CrowdingWindows.lean) on which $(B(t)-A(t))/Z(t)>d+1$ for all sufficiently large $k$ depending on $t$. Indeed the [clipped logarithm](../cascade/CascadeLevel.lean) has to drop more than the allowance permits on at least one step. A trial state at its right endpoint shows the strict drop [persists nearby](CrowdingSlope.lean).
2. For each $t$ the ratio $Z(t)/\lambda(t)^{2k}$ tends to a strictly positive finite limit. [Baire's theorem](CrowdingUniform.lean) gives a smaller closed interval with nonempty interior on which, for all sufficiently large $k$ simultaneously,
   $$
   \lambda(t)^{2k}\le k Z(t),\qquad Z(t)\le k\lambda(t)^{2k},\qquad (d+1) Z(t)\le B(t)-A(t).
   $$
3. Since the polynomials have degree at most $2k$, for each $t$ some [violating coefficient](CrowdingHeavy.lean) accounts for enough weight to satisfy
   $$
   \lambda(t)^{2k}\le k(2k+1)B_i t^i.
   $$
   On the other hand, [counting positions](CrowdingMarks.lean) gives $B_i t^i\le k Z(t)$.
4. For a unit positive ground vector at $xy$ the walk has Rayleigh quotient $P+tQ$, where $P\ge1$ and $Q>0$. The quotient is a [supporting line](CrowdingSupport.lean) for $\lambda$. Its slope is bounded below on our interval by the slope of any such line at a smaller positive coupling. The identity
   $$
   (P+x^2 Q)(P+y^2 Q)=(P+xy Q)^2+PQ(y-x)^2
   $$
   therefore gives $\lambda(x^2)\lambda(y^2)\ge(1+\delta(y-x)^2)\lambda(xy)^2$ for some $\delta>0$.
5. If the same $i$ carries enough weight at $x^2$ and $y^2$, multiply the two lower bounds and use the upper bound at $xy$. [Cancellation](CrowdingClash.lean) gives $(1+\delta(y-x)^2)^{2k}\le k^{12}$ for $k\ge3$.
6. Sample $L_{n,k}+1$ equally spaced square roots on a fixed positive subinterval. The [pigeonhole principle](CrowdingRepeat.lean) supplies a repeated index with $y-x$ at least the interval width divided by $L_{n,k}$. Taking logarithms proves the stated bound.

## Verification

The [audit](CrowdingAudit.lean) lists 43 theorems. The [kernel replay](records/replay.log) checks 1087 declarations across 117 modules against the base library. After following the [base build instructions](../../README.md#verify-the-proofs), run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/crowding/check.py
~~~

The checker accepts `--lake` for an alternate directory containing the prerequisite outputs.
