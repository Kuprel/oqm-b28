# A test using powers from the empty configuration

[Diagonal estimate](AnchorPowerDiagonal.lean) · [Shift](AnchorPowerShift.lean) · [Dissipation](AnchorPowerEnergy.lean) · [Iteration](AnchorPowerOrbit.lean) · [Convergence](AnchorPowerLimit.lean) · [Signs](AnchorPowerMoment.lean) · [Bulk theorem](AnchorPowerTest.lean) · [Replay](records/replay.log)

The [vacuum rotation](../anchorangle/README.md) tests a quadratic expression $F_z$ on a ground vector. The criterion here uses matrix powers and never needs that vector as input. Its remaining hypothesis is a sign question on an unbounded family of finite problems.

For $k$ free bits let

$$
 s=1+(t-1)^2+k(2+t)^2,\qquad M=sI-D_k(t)^2,\qquad v_j=M^j\delta_0.
$$

The vector $\delta_0$ has just one nonzero entry, a one at the empty configuration. The matrix $M$ is entrywise nonnegative for $t>0$. There is no square root, normalization or diagonalization in this iteration.

## Consequence for the bulk

Suppose there are arbitrarily large $k$ for which the following holds. For each positive root strictly between the first and last positive roots, each splitting $k=n+1+m$ with $m,n>0$, and each pair $z$ of arm labels, we have

$$
  F_z(v_j)=r_0(v_j)q_z(v_j)+q_0(v_j)r_z(v_j)\ge 0
$$

for arbitrarily large $j$. The subsequence of exponents can depend on everything else. Then the periodic bulk density vanishes from its first zero through $1/2$.

Any return to positive density forces a **fixed root, splitting and label at each sufficiently large length** with $F_z(v_j)<0$ for every sufficiently large $j$. Lean proves this implication, leaving the sign of the powers at unbounded lengths open.

## Convergence argument

Write $H=D_k(t)^2$. The block recursion bounds each diagonal entry by $s-1$. Since $H$ is positive semidefinite and has nonpositive off-diagonal entries, for every real $w$,

$$
 w^\top H w\le w^\top H w+|w|^\top H|w|\le 2(s-1)w^\top w.
$$

For $x_j=s^{-j}v_j$, expanding the next squared norm and applying this estimate to $D_k(t)x_j$ gives

$$
 \|x_{j+1}\|^2+\frac{2}{s^2}\|D_k(t)x_j\|^2\le\|x_j\|^2.
$$

The residual therefore tends to zero. At a positive root, the positive unit kernel vector $u$ spans the kernel. The inner product with $u$ is exactly $u(0)$ at every step. Every cluster point must equal $u(0)u$, and compactness of the coordinate box gives convergence. The limit of the normalized quadratic expression is $u(0)^2F_z(u)$. Strict negativity in the limit persists for every sufficiently large exponent.

## Reproduction

With the base Lean library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/anchorpower/check.py
~~~

The checker rebuilds the dependencies, audits 23 statements and replays 43 declarations across seven new modules.
