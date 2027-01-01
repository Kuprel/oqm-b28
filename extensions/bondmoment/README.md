# A spatial moment determines the slope at a cut root

[Bond formula](BondMomentStrip.lean) · [Sum](BondMomentSum.lean) · [Order test](BondMomentOrder.lean) · [Transition theorem](BondMomentTest.lean) · [Audit](BondMomentAudit.lean) · [Kernel replay](records/replay.log)

Take a cut with $n$ free bits and $n+1$ field directions. Let $t>0$ and let $u$ be a positive unit vector with $D_n(t)u=0$. Write $w_i=u^{\mathsf T}\gamma_i u$ for the contribution from site $i$ to the derivative. For $0\le i<n$ define

$$
b_i=\tfrac12 u^{\mathsf T}\gamma_i (I-X_{i+1}X_{i+2})u,\qquad
M=\sum_{i=0}^{n-1}(n-1-2i)b_i .
$$

Here $X_k$ flips bit $k$ and is the identity for $k\ge n$. Thus $b_{n-1}=0$. Lean uses a [recursive definition](BondMomentStrip.lean) of $b_i$. At $i=0$ pair the two branches $x,y$ of the first bit as $x^{\mathsf T}(I-J)y$, with $J$ the [first bond on the remaining bits](../../Kitaev/Cut/Cube.lean). At each preceding bit subtract the occupied branch from the empty branch. This gives the sign in $\gamma_i=Z_0\cdots Z_{i-1}X_i$.

## Two identities

For adjacent sites the local slopes satisfy

$$
t(w_{i+1}-w_i)=2(b_i-b_{n-1-i}).
$$

The [proof](BondMomentStep.lean) pairs $\gamma_i u$ with $D_n(t)\gamma_{i+1}u$. [Reflection](../mirrorsite/README.md) exchanges this scalar with the one at the reflected bond. Symmetry of the charge reverses the order of the two factors. The [block expansion](BondMomentPair.lean) of the anticommutator identifies the contribution $b_i$.

Multiply by $n-i$ and sum over the bonds. [Theorem value](BondMomentSum.lean) gives

$$
t\,u^{\mathsf T}D_n'(t)u=(n+1)t w_0+2M.
$$

The first term on the right is strictly positive. [Theorem agree](BondMomentOrder.lean) also expresses the same quantity in terms of the [three contributions from the occupied blocks](../kink/README.md).

## Consequences for the bulk

If the density returns to positive values after its first zero, [theorem necessary](BondMomentTest.lean) finds an interior root on every sufficiently large cut at which both of the following hold.

* $2M\le -(n+1)t w_0<0$.
* Some $i$ with $2i<n$ has $b_i<b_{n-1-i}$.

This yields two sufficient tests for a single transition. On arbitrarily large cuts, at every root strictly between the first and last positive roots, it suffices to prove either the strict reverse of the first bound or the reflected ordering $b_i\ge b_{n-1-i}$ throughout the left half. The first test allows some local slopes to be negative. Proving a test for unbounded lengths remains open.

## Reproduction

With the base Lean library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/bondmoment/check.py
~~~

The checker rebuilds dependencies, audits 18 theorems and replays all 55 declarations in six modules.
