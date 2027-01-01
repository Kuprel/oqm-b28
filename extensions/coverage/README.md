# How long must the walk be?

[Integer counts](CoverCounts.lean) · [Quotient](CoverRatio.lean) · [Length threshold](CoverLength.lean) · [Joint limits](CoverGrowth.lean) · [Necessary condition](CoverNecessary.lean) · [Replay](records/replay.log)

Use the walk and the two positions from the [endpoint theorem](../odds/README.md). Let $n$ be the number of bits and $k$ the walk length. For $n\ge2$ put

$$
 T(n)=\frac{n-1}{4}\log\!\left(\frac{6n}{85}\right).
$$

At every length $0<k\le T(n)$, **every inspected column has $A_i>B_i$**. The last low position $R$ takes its default value zero. At lengths $k\ge15$ in this range the first high position $L$ is exactly $\lceil 9k/100\rceil$.

## Why the order of the limits matters

Suppose both sizes grow without bound and $k\le T(n)$ eventually. This includes every sequence with $k/n$ bounded above. The [joint limits](CoverGrowth.lean) satisfy

$$
 \frac{2-R/k}{4}=\frac12,\qquad
 \frac{2-L/k}{4}\longrightarrow\frac{191}{400},\qquad
 \frac{\max(R-L,0)}k=0
$$

where the equalities hold eventually. Both endpoint estimates are too large, even though the measured separation is zero. In particular, a diagonal sequence with these lengths and zero measured separation says nothing about a single transition.

[Theorem required](CoverNecessary.lean) shows that any sequence along which the first endpoint estimate converges to the true first zero must have $k>T(n)$ eventually and $k/n\to\infty$. This is a necessary condition. A sufficient length for a joint limit is a separate question. The [equivalence](../odds/OddsTest.lean) uses arbitrarily long walks at each of arbitrarily large cuts.

## A bound in every column

With $H_i$ the empty-start count and $S_i$ the sum over singleton starts, set $A_i=H_i+S_i$ and $B_i=H_{i+1}$. For every $n\ge1$, every $k$ and every $0\le i\le k$,

$$
 n\left(\frac{n-1}{n+3}\right)^k H_i\ \le\ S_i\ \le\ n H_i .
$$

Here $0^0=1$. The [integer version](CoverCounts.lean) clears denominators. For $i<k$ the empty-start counts at both indices are strictly positive. The [marked-step bound](../shade/ShadeRatio.lean) gives $2(i+1)B_i\le 3(k-i) H_i$. For inspected fractions $0.09\le i/k\le0.16$ this yields

$$
 \frac{A_i}{B_i}>\frac{6}{91}\left(1+n\left(\frac{n-1}{n+3}\right)^k\right).
$$

Using $1+4/(n-1)\le\exp(4/(n-1))$ gives the stated length threshold.

## Removing a site choice

Let $X_j$ flip bit $j$. Once choices controlled by $j$ are removed, $X_j$ commutes with the remaining moves. A walk that never selects $j$ can start with that bit set simply by toggling it throughout.

For the quantitative estimate use vectors nonnegative both entrywise and after the Walsh transform, as in the [cone comparison](../shade/README.md). At fixed mark count let $v$ be the vector of counts by start. It lies in this cone. Compare $x^\top X_j v$ with $x^\top v$ for every $x$ in the cone.

* For either kind of step, apart from the unconditional stay, write the matrix as $P+Q$. The [removed part](CoverRemove.lean) $Q$ is the collection of moves controlled by $j$ and $P$ contains the other sites.
* Both matrices are symmetric and preserve the cone. A [single site](CoverCosts.lean) contributes between $2x^\top v$ and $8x^\top v$. Thus $x^\top P v$ is at least $(n-1)/(n+3)$ times $x^\top(P+Q)v$.
* If $x^\top X_j v\ge c\,x^\top v$ for all such $x$, use $P x$ in that inequality. The [commutation](CoverExchange.lean) of $P$ with $X_j$ and entrywise nonnegativity of the omitted part prove the next comparison with factor $c(n-1)/(n+3)$. An unconditional stay retains the old factor.

Start with the all-ones vector and factor one. [Induction](CoverOrders.lean) adds the possible ordinary and marked contributions in each column. Testing against the empty coordinate and [summing](CoverSingle.lean) over $j$ gives the claimed lower bound. Walsh positivity makes the empty coordinate at least as large as each singleton coordinate, giving the upper bound.

## Verification

The [audit](CoverAudit.lean) covers 88 statements. Independent kernel replay checked 2145 declarations across 252 modules. The only excluded declaration was the compiler-generated `flipAt._unsafe_rec` implementation helper. The logical definition and all theorems were replayed. Follow the [build guide](../synthesis/README.md) through the zero interval at $t=0.098$ with the pinned Lean version. Then run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/coverage/check.py
~~~

Use `--lake` to select a different directory containing prerequisite outputs.
