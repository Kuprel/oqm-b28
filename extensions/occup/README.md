# A test on the suffix after an occupied bit

[Exact slope formula](OccupMargin.lean) · [Marked bit](OccupMarked.lean) · [Transition tests](OccupTest.lean) · [Replay record](records/replay.log)

For a second transition to occur, a concrete inequality on squared differences must fail at every sufficiently large cut. It suffices to prove the inequality at arbitrarily large lengths. This reduction is proved in Lean. Establishing the inequality at those lengths remains open.

## The inequality

Write $u$ for a nonnegative unit kernel vector of the [cut charge](../../Kitaev/Cut/Cube.lean) $D_n(t)$ at a positive root strictly between the smallest and largest positive roots. Mark a prefix ending in a 1 with an odd number of 1s in the prefix. Fix those bits of $u$, leaving a vector $v$ on $m$ remaining bits. Do not renormalize.

* $p_j(v)$ is the sum of $v(x)^2$ over strings with exactly $j$ ones.
* $G(v)=\sum_x (v(0,x)-v(1,x))^2$, with $G(v)=0$ for $m=0$.
* $d_j(v)$ sums $G$ on all slices of $v$ obtained by stopping at the $(j+1)$st one. For instance, $d_0(v)$ sums $G$ on $v(1,\cdot),v(01,\cdot),v(001,\cdot),\dots$ up to the last bit.

The sufficient inequality is

$$
G(v) \le d_0(v) + \frac{p_0(v)+p_1(v)}{2}.
$$

The [suffix test](OccupTest.lean) requires this for each such prefix leaving at least one bit, each interior root and each of its nonnegative unit kernel vectors at the chosen lengths. The restrictions on the prefix matter. For an arbitrary vector on one bit, the inequality can already fail at $(1,0)$.

## Derivation

Let $\Gamma_n$ be the [direction](../localize/CutDirection.lean) of the affine family $D_n(t)$. The [block recursion](OccupSplit.lean) gives

$$
\langle u,D_n(0)u\rangle = -\lVert u\rVert^2 + 2\sum_{j=0}^{n-1} (-1)^j d_j(u).
$$

In fact, for $A(u)=\sum_j(-1)^j d_j(u)$, the recursion is $A(u)=A(u_0)-A(u_1)+G(u_1)$ with $u_i=u(i,\cdot)$. For $D_n(t)u=s u$ and $\lVert u\rVert=1$, distribute all the squared mass except the vacuum term over pairs of adjacent occupation counts. For every $2M\ge n$, [exact_slope](OccupMargin.lean) gives

$$
t\langle u,\Gamma_n u\rangle
= s + u(0^n)^2 + \sum_{k=0}^{M-1} b_{2k}(u),
\qquad
b_j(u)= p_{j+1}(u)+p_{j+2}(u)-2(d_j(u)-d_{j+1}(u)).
$$

At a positive root with $s=0$ the vacuum term is strictly positive. Nonnegativity of the $b_{2k}$ alone suffices by [single_of_sectors](OccupTest.lean). A negative $b_j$ forces a negative value of $p_0+p_1+2(d_0-G)$ on at least one slice after the $(j+1)$st occupied bit. To see this, [split on the first bit](OccupMarked.lean). For $j>0$, one obtains $b_j(u_0)+b_{j-1}(u_1)$. For $j=0$, the sum is $b_0(u_0)+p_0(u_1)+p_1(u_1)+2(d_0(u_1)-G(u_1))$. An empty slice cannot have a negative value.

The [interior root argument](../turn/README.md) supplies a root with nonpositive slope at every sufficiently large length if the energy density ever becomes positive again above its first zero. The [cost_obstruction theorem](OccupTest.lean) takes just one such root and produces the violating slice.

## Verification

The [audit](OccupAudit.lean) checks all 40 new theorems. The [kernel replay](records/replay.log) checks 183 declarations across 19 modules, including the interior root argument. From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/occup/check.py
~~~
