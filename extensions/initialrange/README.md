# A growing interval of strict adjacent-count comparisons

[Square-length theorem](InitialRangeStrict.lean) · [Quantitative margin](InitialRangeGain.lean) · [Remaining interval](InitialRangeMiddle.lean) · [Replay](records/replay.log)

Let $c_{k,j}$ be the [path count](../survival/README.md) at length $k$ with $j$ marked steps on an $N$-site ring. For **every $N\ge3$**, at length $k=N^2$, the strict comparisons

$$
 (j+1)c_{k,j+1} < (2k-j)c_{k,j}
$$

hold for $1\le j\le 1+\lfloor N/1000\rfloor$. In particular each fixed positive index is covered at all sufficiently large sizes. The same inequality holds for $N>512$, $1\le j\le k\le100N^2$ and $1000N(j-1)\le k$.

The [first six](../forward/README.md) and [last twelfth](../terminal/README.md) results continue to hold independently. At $k=N^2$ the [remaining sufficient condition](InitialRangeMiddle.lean) for a single transition is to check the weak inequalities for arbitrarily large rings at the indices

$$
 6\le j,\qquad N<1000(j-1),\qquad 12j<11k .
$$

The initial range grows linearly in $N$, whereas the total number of indices grows quadratically. Establishing the remaining condition is still open.

## Propagation of a difference

Write $R_j(k)=((2k-j)c_{k,j}-(j+1)c_{k,j+1})/c_{k,0}$ and let $D_{\ell,i}$ be the [normalized singleton return counts](../walkgap/README.md). For the index $j=r+1$, set

$$
 f_{\ell,0}=2D_{\ell,0},\qquad
 f_{\ell,i+1}=(i+3)D_{\ell,i+1}-(2\ell-i)D_{\ell,i}.
$$

Iterating the [difference recurrence](../forward/ForwardScale.lean) gives the [exact formula](InitialRangeSource.lean)

$$
 R_{r+1}(k)=\sum_{\ell<k}\sum_{i=0}^r
 \binom{2(k-\ell-1)}{r-i} f_{\ell,i}.
$$

Every step after the contribution at length $\ell$ applies [Pascal's rule](InitialRangePascal.lean) twice. This explains the exponent in the binomial coefficient.

## Lower bound for the positive terms

Suppose $N>512$, $N\le k\le100N^2$ and $1000Nr\le k$. Write $s=1/(1998N)$ and $B=\binom{2k}{r}$. Then $r\le s(2k-r)$. It follows that $\binom{2k}{r-i}\le B s^i$ for $0\le i\le r$, by [adjacent binomial ratios](InitialRangeRatio.lean).

For $\ell<N$, pulling $2\ell+2$ steps out of the binomial coefficient costs at most $2NsB$ by Pascal's rule. The coefficient of $f_{\ell,0}$ is therefore at least $(998/999)B$. A [path that always avoids its occupied site](InitialRangeStay.lean) gives

$$
 D_{\ell,0}\ge(1-1/N)^\ell\ge 1-\ell/N .
$$

In particular $\sum_{\ell<N}2D_{\ell,0}\ge N$. Thus the terms with $i=0$ contribute at least $(998/999)BN$.

## Upper bound for the losses

For each $i\ge0$, $f_{\ell,i+1}\ge-2(\ell+1)D_{\ell,i}$. The [other terms](InitialRangeLoss.lean) contribute at least

$$
 -2Bs\sum_{\ell<k}(\ell+1)\sum_{i=0}^\ell D_{\ell,i}s^i
 \ \ge\ -2Bs\cdot995N^2=-\frac{995}{999}BN,
$$

by the [return moment bound](../walkgap/WalkGapBound.lean). Subtracting leaves the margin $R_{r+1}(k)\ge BN/333$. The previous first-six result takes care of the small sizes at $k=N^2$ and the case $r=0$ when $k<N$.

## Verification

The Lean namespace is `Theory.KitaevPauli.Ring.InitialRange`. The size parameter in the sources is $n=N-3$. The [audit](InitialRangeAudit.lean) checks 39 statements. Independent [kernel replay](records/replay.log) checked 891 declaration types across 71 modules, including 63 prerequisites.

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/initialrange/check.py
~~~
