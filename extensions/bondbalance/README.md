# A local flip balance for two singular bond strengths

[Rotation](BondBalanceRotate.lean) · [Charge identity](BondBalanceLink.lean) · [Partner](BondBalanceAction.lean) · [Local flips](BondBalanceCurrent.lean) · [Energy estimate](BondBalancePlane.lean) · [Endpoint test](BondBalanceWitness.lean) · [Transition theorem](BondBalanceTest.lean) · [Audit](BondBalanceAudit.lean) · [Replay](records/replay.log)

Suppose a [cut](../../Kitaev/Cut/Cube.lean) with $n$ free bits has a positive unit kernel vector $u$ at coupling $t>0$. Write $J=P_iX_{i+1}$, where $P_i=Z_0\cdots Z_{i-1}$ and $X_n=I$. Set $A=D_n(t)+J$. Suppose a [weakened bond](../weakbond/README.md) gives a positive unit kernel vector $v$ for $A-hJ$ at $0<h<1$.

## An equality with no signs on earlier bits

Write a configuration as $(x,\sigma,y)$ with $\sigma$ the bit at $i$. Let $Ty$ flip the first bit of $y$, fixing the empty suffix. Then

$$
  \sum_{x,y} u(x,0,y)v(x,1,Ty)
  =
  \sum_{x,y} v(x,0,y)u(x,1,Ty).
$$

Indeed, the real skew matrix $R=P_i Z_i X_i$ has square $-I$, commutes with $J$ and anticommutes with $A$. Thus $Rv$ belongs to the kernel at strength $-h$. Symmetry gives $u^\top J Rv=0$, alongside the known $u^\top Jv=0$. In $JR=Z_i X_i X_{i+1}$ the two parity strings cancel. The [mixed identity](BondBalanceAction.lean) even computes the difference of the two sums when the second eigenvalue is nonzero.

## Strengthening the two-arm bound

Let $d$ be any nonnegative lower bound for $A^2$, in particular the sum of the two [arm energies](../weakarm/README.md). Put $r=u^\top v$ and $q=(Ru)^\top v$. Testing $A^2\ge dI$ on $v-pu-zRu$ and optimizing over both real coefficients gives

$$
 (h-d)^2r^2+(h+d)^2q^2 \le (1-d)(h^2-d).
$$

If $c$ is a lower bound on the gap of either squared charge, then

$$
 c\bigl(d(1-h)^2+(h+d)^2q^2\bigr) \le (h-d)^2(1-h)^2 .
$$

These estimates retain the extra nonnegative term involving $q^2$ even though no sign of $q$ is assumed.

## An exclusion test using only the original zero

Set $M=JA$ and $\ell=\sqrt d$. Choose a real vector $w$ and two pairs of real coefficients $(a_z,b_z)$, one pair for each $z=\ell,1$. Require both vectors

$$
 (M^\top-zI)w + a_z Ju + b_z JRu
$$

to be entrywise nonnegative, with at least one strictly positive entry between them. This is a finite system of linear inequalities. Its feasibility would exclude the second zero because $Mv=hv$, $\ell<h<1$ and both added terms pair to zero with $v$. The two dot products are $(h-\ell)v^\top w$ and $(h-1)v^\top w$. They cannot both be nonnegative with one positive.

Lean proves that a return of positive bulk density forces the local equality, both energy bounds and failure of this test on a minimizing negative bond in every sufficiently large cut. The theorem `single` states a sufficient condition for B28. Feasibility at these potential obstructions along an unbounded sequence of sizes is open.

## Reproduction

With the base Lean library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/bondbalance/check.py
~~~

The checker rebuilds dependencies, audits 27 statements and replays 66 declarations in seven modules.
