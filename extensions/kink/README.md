# The signed energy at a cut root

[Identity](KinkBudget.lean) · [Squared norms](KinkMass.lean) · [Bulk implication](KinkTest.lean) · [Audit](KinkAudit.lean) · [Kernel replay](records/replay.log)

At a positive cut root, Lean proves an exact formula for the total slope. The formula groups amplitudes by the first occupied bit and the last bit that changes sign in the X basis. It yields two sufficient tests for a single thermodynamic transition. Establishing either test at unbounded sizes remains open.

## Three contributions

Let $u$ be a positive unit vector with $D_n(t)u=0$ and $t>0$. Use $G=\partial_t D_n(t)$, $F=-D_n(0)$ and $|\pm\rangle=(|0\rangle\pm |1\rangle)/\sqrt2$. Write $u_{ij}$ for the component with prefix $0^i1$, suffix $-+^{n-j-1}$ and arbitrary bits between them, for $0\le i<j<n$. The remaining subspace has the orthonormal basis $|0^n\rangle$ and $|0^i1+^{n-i-1}\rangle$ for $0\le i<n$.

* $K$ is the squared mass on that remaining subspace.
* $A$ is the squared mass of the components with $j=i+1$.
* $R$ is the squared mass of the components with $j\ge i+2$. Write $B$ for their total signed energy, the sum of $u_{ij}^{\mathsf T} F u_{ij}$.

The [norm identity](KinkMass.lean) gives $K+A+R=1$. The [energy identity](KinkBudget.lean) gives

$$
t u^{\mathsf T}G u=K-3A+B.
$$

The coefficient $-3$ comes from the first occupied bit followed immediately by a minus sign in the X basis. The [one-bit calculation](KinkProject.lean) gives the contribution of this pair and its constant component as $((x+y)^2-3(x-y)^2)/2$ for amplitudes $x,y$.

## Recursive implementation

Lean avoids square roots by using [averages and duplication](KinkTail.lean). Splitting on the first bit restricts $F$ to the [forms](KinkCharge.lean) $F_{n-1}$ and $2T_{n-1}-F_{n-1}$, where $T$ flips the first remaining bit and $T_0=1$. Once the first occupied bit is fixed, the proof averages the last bit and takes the orthogonal remainder. [The two parts decouple](KinkProject.lean). Each average carries a factor of two in the quadratic form. Iterating produces the three contributions above.

## What remains

A second transition would force $K+B\le3A$ at an interior root of every sufficiently large cut. [Theorem single_total](KinkTest.lean) therefore only needs the strict opposite inequality at all interior roots along an unbounded sequence of sizes. This includes possible compensation between different separations.

[Theorem single](KinkTest.lean) gives a more local alternative. In every occupied block, require $3(x-y)^2\le(x+y)^2$ after averaging down to one bit. At every preceding step require the energy of the orthogonal remainder to be nonnegative. Then $t u^{\mathsf T}G u\ge u(0^n)^2>0$.

## Reproduction

With the base Lean library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/kink/check.py
~~~

The checker rebuilds dependencies, audits 38 statements and replays all 167 declarations in the six new modules.
