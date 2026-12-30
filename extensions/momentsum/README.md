# A polynomial criterion for a single transition

Let $p$ be the least coupling in $[0,1/2]$ at which the limiting energy density vanishes. [Theorem single_iff_separated](MomentInterval.lean) proves that the density vanishes throughout $[p,1/2]$ **if and only if** the following statement holds.

> For every integer $n\ge0$ there exist an integer $m>n$ and a rational $0<r<1$ such that
> $$P_n(t)<0\quad\text{on }[1/(2(n+1)),r],\qquad P_m(t)>0\quad\text{on }[r,1].$$

Each proposed pair can be checked using just two integer polynomials on rational intervals. The statement for **all** $n$ is open. The [finite calculation](records/coefficients.log) gives witnesses for $0\le n\le8$ with $m=n+1$. This calculation is separate from the general Lean proof.

## The polynomial

Write $\alpha=1/(2+t)$, $t>0$. Use the [one-pin cut](../splice/README.md) with $n$ free bits and $N=n+1$ sites. Its real symmetric charge $C_n$ has size $d=2^n$. Start with $C_0=[t]$ and $T_0=[1]$, and set

$$
C_{n+1}=\begin{pmatrix} C_n&tI\\ tI&-C_n-2T_n\end{pmatrix},
\qquad
T_{n+1}=\begin{pmatrix}0&I\\ I&0\end{pmatrix}.
$$

[MomentPoly](MomentPoly.lean) defines this recursion over $\mathbb Z[t]$ and checks evaluation of

$$
P_n(t)=d\det(C_n)^{2N}-\left\|\operatorname{adj}(C_n)^N\right\|_F^2 .
$$

For $t>0$ the charge is invertible. Dividing the squared norm by $\det(C_n)^{2N}$ gives $\mathrm{tr}((C_n^2)^{-N})$. If $s_n^2$ is the smallest eigenvalue of $C_n^2$, this trace lies between $s_n^{-2N}$ and $d s_n^{-2N}$. [MomentPower](MomentPower.lean) proves the bounds directly from the action on column vectors.

* If $P_n(t)\ge0$, then $s_n^2\ge 2^{-n/N}>1/2$. The one-pin criterion gives positive density.
* If the density is positive, $s_n$ eventually exceeds $1$, so $P_n(t)>0$ for all sufficiently large $n$.

Thus the density is zero exactly when $P_n(t)<0$ for every $n$. See [MomentTest](MomentTest.lean) and [MomentSigns](MomentSigns.lean).

## Why separation is equivalent

Let $L$ denote the limit of the largest positive roots of the signed charge **with both pins**. The density at $L$ in the $t$ variable vanishes, and it is positive for every $t>L$. Also $L<1$.

1. Suppose there is a single transition. For each $n$, the set of $t\in(0,1]$ where $P_n(t)\ge0$ is compact. Indeed the vacuum trial vector gives $s_n^2\le(n+1)t^2$, so such points obey $t\ge 1/(2(n+1))$. If the set is nonempty its minimum exceeds $L$. Choose a rational $r$ strictly between them, or any rational $L<r<1$ for the empty set. This gives the first inequality. The density has a positive minimum on $[r,1]$. The [uniform finite-size estimate](MomentCompact.lean) gives the second inequality for every sufficiently large $m$.
2. If there is a second transition, the [descent argument](../descent/README.md) gives some $0<x<L$ with positive density. Choose $n$ with $P_n(x)\ge0$. The first inequality would force $r<x$, and the second would imply $P_m(L)>0$. This contradicts the zero density at $L$.

## A sufficient coefficient test

Say a polynomial splits at $k$ if its coefficients below degree $k$ are nonpositive and those from $k$ on are nonnegative. If $0<x\le y$, comparing the terms gives

$$P(y)\ \ge\ (y/x)^k P(x).$$

[Theorem single_of_split](MomentSigns.lean) shows that a split for arbitrarily large $n$ suffices. If two particular polynomials split and $0<a\le b$ satisfy $P_m(a)>0>P_n(b)$, [separated_of_endpoints](MomentPair.lean) gives both interval inequalities for every $r\in[a,b]$. The finite records use $a=\mathrm{high}_m/2^{24}$ and $b=\mathrm{low}_n/2^{24}$.

## Reproduction

Run from the repository root with the pinned Lean toolchain. The [replay](records/replay.log) covers 246 declaration types in 24 modules, with no skipped entries. The [40 theorem audits](records/axioms.txt) use only the standard Lean axioms.

~~~sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/momentsum/check.py
~~~

The separate [calculation](finite.py) uses Python and python-flint. A small run can end at any earlier size.

~~~sh
nice -n 10 python3 -B extensions/momentsum/finite.py --last 9 > /tmp/b28-coefficients.log
cmp extensions/momentsum/records/coefficients.log /tmp/b28-coefficients.log
~~~

For each length the script interpolates the low characteristic coefficients of $C_n$ at $d+1$ consecutive integers. Each coefficient has degree at most $d$ because the entries are affine in $t$. Multiplying the characteristic polynomial at $\pm i\sqrt z$ yields $\det(z I+C_n^2)=\sum_j p_j z^j$. A fresh integer evaluation checks this step. Newton's identities then compute $p_0^N\mathrm{tr}((C_n^2)^{-N})$ over the integers. At $t=1$ and $t=-2$ the script checks the result against the original adjugate formula.

Each output row gives the degree of $P_n$, its first positive coefficient index, strictly signed endpoints in units of $2^{-24}$, and a SHA-256 digest of every coefficient in ascending degree order. The encoding uses decimal ASCII with a line feed after each integer, including the last one.
