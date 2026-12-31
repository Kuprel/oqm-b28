# Pinned return and singleton counts

[Walk](PinRowWalk.lean) · [Integer recurrence](PinRowTable.lean) · [Limit](PinRowEigen.lean) · [Loss estimate](PinRowDensity.lean) · [Obstruction](PinRowEscape.lean) · [Adjacent test](PinRowTest.lean)

The question is whether the periodic energy density stays zero after its first zero $p$ in $[0,1/2]$. This reduction uses a walk started at the empty configuration. A second transition would force a large decrease in a ratio of two integer counts. A **bounded** decrease along suitable subsequences suffices to exclude it.

Lean proves the reduction. The required control at unbounded sizes and lengths remains open.

## Counting paths

There are $n$ bits on an $(n+1)$-site cut. Let $F_n$ flip the first bit and $J_n$ flip the first two bits, omitting any bit beyond the end. With $A_0=B_0=0$, set

$$
A_{n+1}=\begin{pmatrix} A_n+4I&0\\0&A_n+4J_n\end{pmatrix},\qquad
B_{n+1}=\begin{pmatrix} B_n+4I&2F_n\\2F_n&B_n\end{pmatrix}.
$$

Take the first bit as the block index. An ordinary step has multiplicities $I+A_n$ and a marked step has multiplicities $B_n$. Start at the empty bit string. Count paths of length $k$ with exactly $j$ marks. Write $c_j$ for returns to the empty string, $q_j$ for the sum over the $n$ strings of weight one, and $b_j=c_j+q_j$. For $n>0$ all $c_j$ with $0\le j\le k$ are positive.

The [comparison](PinRowOrder.lean) with factor $K\ge 1$ is

$$
b_i c_j\le K c_i b_j \qquad(0\le i<j\le k).
$$

It bounds every downward change of $b_j/c_j$. For $K=1$ it suffices to check the $k$ adjacent comparisons $q_i c_{i+1}\le c_i q_{i+1}$.

## Why these counts detect a transition

Put $t=1/\alpha-2>0$ and $W=I+A_n+tB_n$. The [identity](PinRowCharge.lean)

$$
W=\big(1+(t-1)^2+n(2+t)^2\big)I-D_n(t)^2
$$

relates the walk to the [cut charge](../turn/README.md). Let $u$ be the positive unit ground vector of the square, with $D_n(t)u=s_n(t)u$. Reading the empty row of the charge gives

$$
1+s_n(t)=t\left(1+\frac{\sum_{|x|=1}u(x)}{u(0)}\right)
=t\lim_{k\to\infty,\ k\ \mathrm{even}}\frac{\sum_j b_j t^j}{\sum_j c_j t^j}.
$$

[Pairing](PinRowCompare.lean) the terms with indices $(i,j)$ and $(j,i)$ for $0<t<r$ shows that, if the comparison with $K$ holds for arbitrarily large even $k$, then

$$
\frac{1+s_n(t)}t\le K\,\frac{1+s_n(r)}r.
$$

In particular $K=1$ rules out two distinct positive determinant roots at that size. If the bulk density vanishes at $r$, the signed line there is negative. This gives $-1<s_n(t)<K-1$. A [trial state estimate](PinRowDensity.lean) yields

$$
(n+1)\,\mathrm{densityE}\big(1/(2+t)\big)
\le\frac{5K^2}{(2+t)^2}.
$$

## Quantifiers

* [Sufficiency](PinRowEscape.lean). For each $d>0$ it suffices to find **one** size $n$ and $K\ge1$ with $K^2<d(n+1)$ at which the comparison holds for arbitrarily large even lengths. In particular any fixed $K$ on an unbounded set of such sizes works.
* [Necessary failure](PinRowEscape.lean). If the two limiting roots differ, there is a fixed $d>0$ such that for **every** $n$ and $1\le K<\sqrt{d(n+1)}$, all sufficiently large even lengths violate the comparison. The length threshold may depend on $n,K$.
* [Integer version](PinRowTest.lean). It suffices that for arbitrarily large $n$, the adjacent comparisons hold for arbitrarily large even lengths.

## Finite checks

The smallest positive size is exceptional. At $n=1,k=2$ the ratios $q_1/c_1=1/2$ and $q_2/c_2=2/5$ decrease. The [exact calculation](table.py) checks all adjacent pairs for $2\le n\le 12$ and $1\le k\le108$. [All 64,746 comparisons](records/counts.log) are strict in the increasing direction. This is finite evidence outside Lean.

The script uses integer evaluation at a power of two greater than $(1+10n)^{108}$. This bounds the total number of walks of every tested length, since each column sum at $t=1$ is at most $1+10n$. Coefficients can therefore be read as digits without carries.

## Verification

The [audit](PinRowAudit.lean) covers 72 theorems. The [kernel replay](records/replay.log) checks 300 declarations in 26 modules. With the base library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/pinrow/check.py
nice -n 10 python3 -B extensions/pinrow/table.py | diff - extensions/pinrow/records/counts.log
~~~
