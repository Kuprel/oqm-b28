# Strict adjacent comparisons at quadratic time

[Statements](QuadraticCountsAdjacent.lean) · [Shortfall bounds](QuadraticCountsBounds.lean) · [Weights](QuadraticCountsWeight.lean) · [Binomial estimate](QuadraticCountsWindow.lean) · [Coefficient error](QuadraticCountsDeviation.lean) · [Replay](records/replay.log)

Let $N=n+3$ be the number of sites, $M=2^{N-1}$ and **$k=N^2$**. For the [two directions of a marked step](../duo/README.md), write $c_{ij}$ for the number of walks with $i$ forward and $j$ reverse marks, allowing any odd initial and final configurations. Set

$$
 R_{ij}=\frac{c_{ij}}{MN^k\binom{k}{i}\binom{k}{j}}.
$$

For every positive integer $h$ with $211200000 h^8\le N$, Lean proves [strict_rows and strict_columns](QuadraticCountsAdjacent.lean)

$$
 R_{i+1,j}<R_{ij},\qquad R_{j,i+1}<R_{j,i}
 \quad (0\le i\le h^2,\quad 1\le j\le h^2+1).
$$

Thus every fixed square of positive counts is covered for all sufficiently large rings. The constants are large. Already $h=1$ requires $N\ge211200000$ by this sufficient condition.

The [earlier proof](../untouched/README.md) used $k<N$. Here the walk length is exactly the one in the [single-transition test](../duo/README.md). The range of counts scales as $N^{1/4}$, far below a fixed positive fraction of $k$. The single-transition problem remains open.

## Size of the missing count

Let $D_m(X,Y)$ be the two-variable polynomial for walks from singletons to singletons in the order used by [the balance identity](../duo/DuoIdentity.lean). Put

$$
 d_m(X,Y)=D_m(X,Y)/N^{m+1},\quad c_m=d_m(0,0),\qquad S_k=\sum_{m<k}c_m.
$$

For $N\ge259$ the [ordinary return bounds](../insertions/README.md) give $(N+1)/2\le S_k\le 200N+1$. Put $E_h=35200000 h^6$. For every $h\ge1$ with $4h^2\le N$ and every $0\le i,j\le h^2+1$, the [uniform estimate](QuadraticCountsBounds.lean) is

$$
 ij(S_k-E_h)\le k^2(1-R_{ij})\le ij(S_k+E_h).
$$

For $i\le h^2$, increasing $i$ by one produces a strict increase of the shortfall as soon as $(2i+1)E_h<S_k$. This gives the stated threshold in both directions.

## Coefficient comparison

Write $B=(1+X)(1+Y)$. The [exact expansion](QuadraticCountsExpand.lean) of the shortfall polynomial after extracting its factor $XY$ and dividing by $MN^k$ is

$$
 L=\sum_{m<k} B^{k-1-m} d_m(X,Y).
$$

Compare it with $S_k B^{k-1}$. In each term the signed difference is $B^{k-1-m}$ times

$$
 (d_m(X,Y)-c_m)-(B^m-1)c_m .
$$

The polynomials on either side of the minus sign have nonnegative coefficients. For any weights $a,b\ge0$, multiply the absolute difference of the coefficients of $X^iY^j$ by $a^i b^j$. It is bounded by [adding the two remainders](QuadraticCountsCell.lean) at $a,b$. Summing gives the [weighted error](QuadraticCountsDeviation.lean) bounded by

$$
 B(a,b)^{k-1}
 \sum_{m<k}\left[\frac{d_m(a,b)-c_m}{B(a,b)^m}
  +\left(1-B(a,b)^{-m}\right)c_m\right].
$$

Take $\ell=k-1$, $a=i/(\ell-i)$, $b=j/(\ell-j)$ for $0\le i,j\le h^2$. Then $N(a+b)\le1$ and $N^2(a+b)\le4h^2$. The [two-weight estimate](../tiltedreturns/README.md) bounds the sum by $2200000 h^4$.

## Choosing the weights

For $T_r=\binom{\ell}{r}a^r$, the term $T_i$ is a maximum. The recursion

$$
 rT_r-(r+1)T_{r+1}=(1+a)(r-i)T_r
$$

telescopes separately to the left and right of $i$, giving [the distance bound](QuadraticCountsDistance.lean) $\sum_r |r-i|T_r\le2iT_i$. There are at most $2h$ indices at distance less than $h$. Their terms are at most $T_i$, and all remaining terms sum to at most $2iT_i/h$. Hence $(1+a)^\ell\le4hT_i$. Applying the bound to both variables costs a factor of $16h^2$, giving [the coefficient estimate](QuadraticCountsCompare.lean)

$$
 \left|[X^iY^j]L-S_k\binom{\ell}{i}\binom{\ell}{j}\right|
 \le E_h\binom{\ell}{i}\binom{\ell}{j}.
$$

Finally apply the [binomial shift](QuadraticCountsRatio.lean) and include the two axes, on which the ratio is one.

## Verification

The [audit](QuadraticCountsAudit.lean) checks 57 statements. The [kernel replay](records/replay.log) verifies 140 declarations in fourteen new modules. From the repository root with the base Lean library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/quadraticcounts/check.py
~~~
