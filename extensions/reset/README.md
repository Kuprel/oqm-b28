# A two-vector test for a single transition

[Exact identity](ResetSecant.lean) · [Thermodynamic limit](ResetBulk.lean) · [Walk powers](ResetPower.lean) · [Integer test](ResetFinite.lean) · [Kernel replay](records/replay.log)

Write $p$ for the first zero of the limiting density $e$. Suppose the following integer inequalities hold at arbitrarily large ring sizes $N$, each with arbitrarily large even lengths $L$. Then $e$ vanishes on $[p,1/2]$. Lean proves this implication in [single_of_boxes](ResetFinite.lean). The unbounded case of the inequalities is open.

## Counting walks

Use configurations with an odd number of occupied sites on a ring of $N=n+3$ sites. Let $h$ be the vector of ones. The operators $A,R$ sum over all $N$ choices of a site $i$.

* For $A$, flip $i+1,i+2$ if $i$ is occupied. Otherwise stay put.
* For $R$, the move is allowed only if $i$ is empty. In that case there are two choices, staying put or flipping $i+1,i+2$.

Allow an additional idle move with no choice of site. Set

$$
U=(I+(1+X)A+XR)^Lh,\qquad V=RU,\qquad a=h^\mathsf{T}U,\quad b=h^\mathsf{T}V .
$$

All coefficients are nonnegative integers. A power of $X$ counts marks. An ordinary move may be marked or unmarked and an $R$ move in the power is always marked. The final application of $R$ in $V$ is outside the count. For any polynomial vector $f$ let $f_j$ denote its coefficient of $X^j$.

The test consists of $(2L+1)^2$ inequalities, one for every $0\le i,j\le 2L$.

$$
N\left\langle (aU)_i,(aV)_j\right\rangle
\ \le\
\left\langle (bU)_i,(bU)_j\right\rangle .
$$

The inner product joins two paths by requiring a common configuration at one end. The factors $a,b$ count independent paths with unrestricted endpoints. Lean verifies the [coefficient range](ResetFinite.lean) and shows how to [evaluate the two indices independently](ResetWeight.lean) at arbitrary nonnegative real arguments.

## Why a return would show up

Set $s=(1-2\alpha)/(2\alpha)$, $t=(1-2\beta)/(2\beta)$, where $0<\alpha<\beta<1/2$. Let $u,v$ be positive top eigenvectors of $(1+s)A+sR$ and $(1+t)A+tR$. For positive vectors define

$$
r(u,v)=\frac{\langle u,Rv\rangle}{N\langle u,v\rangle},\qquad
m(u)=r(h,u).
$$

The [projection formula](ResetPair.lean) writes the numerator of $r$ as $2\sum_i\langle P_i u,P_i v\rangle$. Here $P_i$ averages the two choices at an empty site and vanishes at an occupied site. The mean $m(u)$ is twice the expected fraction of empty sites under weights proportional to $u$.

Write $x_\alpha=2E_N(\alpha)/(N(1-2\alpha)^2)$. Taking the inner product of the eigenvalue equation with $h$ gives $m(u)=1+s-sx_\alpha$. Pairing the two equations with $v,u$ and using symmetry gives the [finite identity](ResetSecant.lean)

$$
r(u,v)-m(u)m(v)
=\frac{st}{s-t}\big(m(u)x_\beta-m(v)x_\alpha\big).
$$

If $e(\alpha)=0$, the right hand side [converges](ResetBulk.lean) to

$$
\frac{2st(1+s)}{(s-t)(1-2\beta)^2}\,e(\beta).
$$

Consequently a return to positive density at $\beta>p$ forces $r(u,v)-m(u)m(v)$ to be bounded below by a strictly positive constant at $\alpha=p$ on every sufficiently large ring. Allowing an arbitrarily small positive tolerance in the reverse inequality gives an [equivalent criterion](ResetTest.lean).

## Passing from counts to eigenvectors

Weight the inequalities by $s^it^j$ and sum. This gives $r(U(s),U(t))\le m(U(s))m(U(t))$ after [clearing the positive denominators](ResetClear.lean). The cleared inequality is closed and homogeneous of degree two in each vector. Thus one can normalize each power independently.

The [norm estimate](ResetNorm.lean) uses a positive eigenvector to bound the quadratic form. For the shifted matrix divided by its top eigenvalue the squared norms of successive iterates are decreasing. Polarization gives [coordinatewise convergence of the even powers](ResetEven.lean). A positive multiple of the starting eigenvector supplies a [strictly positive lower bound](ResetPositive.lean) on all iterates of $h$. The added idle move [rules out a sign change](ResetLazy.lean) on the limiting vector. This proves [the passage to positive eigenvectors](ResetPower.lean) without a simplicity or spectral gap assumption.

## Verification

The [audit](ResetAudit.lean) checks all 75 new theorems. The [replay](records/replay.log) checks 402 declarations across 28 modules. From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/reset/check.py
~~~

[boxes.py](boxes.py) is a separate exact integer calculation using rotation orbits with their full multiplicities. The [data](records/boxes.log) cover every length from 0 through 20 at each size from 3 through 21. The comparisons on the axes are equalities. All 218,120 comparisons with both indices positive are strict. The computation is evidence at finite sizes and is independent of the Lean proof.

~~~bash
nice -n 10 python3 -B extensions/reset/boxes.py {3..21} -k 20 > /tmp/b28-boxes.log
cmp /tmp/b28-boxes.log extensions/reset/records/boxes.log
~~~
