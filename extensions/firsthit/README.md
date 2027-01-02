# How much of the binomial bound is missing?

[Singleton steps](FirstHitPoint.lean) · [Expansion](FirstHitExpansion.lean) · [Second moment](FirstHitSquare.lean) · [Main bound](FirstHitOdds.lean) · [Row comparison](FirstHitCompare.lean) · [Replay](records/replay.log)

Fix $N\ge 3$ sites, put $M=2^{N-1}$, and let $c_{ij}$ count [walks of length $k$ on odd configurations](../duo/README.md) with $i$ forward and $j$ reverse marks. Allow arbitrary initial and final states. Write

$$
 b_{ij}=MN^k\binom ki\binom kj,\qquad R_{ij}=c_{ij}/b_{ij}
 \quad(0\le i,j\le k).
$$

Lean proves [odds_bound](FirstHitOdds.lean) for every length and every such pair of indices.

$$
 N(k-1)ij\,c_{ij}\ \le\ (N+k)(k-i)(k-j)(b_{ij}-c_{ij}).
$$

At $k=N^2$ the estimate simplifies. If $k-i\le di$ and $k-j\le dj$ for a natural number $d$, [dense](FirstHitCompare.lean) gives

$$
 R_{ij}\le \frac{d^2}{N-1+d^2}.
$$

For example, $i,j\ge k/20$ gives $R_{ij}\le 361/(N+360)$. The [previous bound](../duo/DuoStrict.lean) gave $R_{ij}\le 1-ij/k^2$.

## An adjacent comparison

For $2\le k\le N+2$ and every $0\le j\le k$ we also get

$$
 R_{2j}\le 1-j/k \le R_{1j}\le R_{0j}=1.
$$

The [lower bound on the row with one forward mark](FirstHitOne.lean) holds at every positive length. The new upper bound on the row with two forward marks uses $(N+k)(k-2)\le 2N(k-1)$. Neither result establishes the adjacent comparison for all counts at length $N^2$. The question of a single transition remains open.

## Counting singleton paths

Use the [two-variable balance](../duo/DuoIdentity.lean). Let $P_k$ be the polynomial with coefficients $c_{ij}$, and $D_k$ the polynomial for paths from singletons to singletons with the two variables exchanged. Set

$$
 B=N(1+X)(1+Y),\quad V=N-1+N(X+Y),\quad A=1+NXY.
$$

Thus $B=V+A$. At each singleton there are $N-1$ ordinary choices and $N$ choices in each marked direction that end at a singleton. In either direction, $N-1$ choices stay put and one moves the particle. Keeping only these paths gives [the coefficientwise lower bound](FirstHitLower.lean) $D_k\ge NV^k$. Consequently

$$
 MB^k-P_k=MXY\sum_{r=0}^{k-1}B^{k-1-r}D_r
 \ \ge\ MNXY\sum_{r=0}^{k-1}B^{k-1-r}V^r .
$$

Multiplying by $A$ also gives [the polynomial inequality](FirstHitExpansion.lean) $AP_k\le MB^k+MNXYV^k$.

For the sharper coefficient estimate take $k\ge 2$, $i,j\ge 1$. Put $m=k-1$ and denote extraction of the coefficient of $X^{i-1}Y^{j-1}$ by brackets. The last sum without the prefactor has coefficient $\sum_{r=0}^m w_r$, where

$$
 w_r=\binom{k}{r+1}[A^rV^{m-r}].
$$

The [two moments](FirstHitMoment.lean) are

$$
 \sum_r(r+1)w_r=k[B^m],\qquad
 \sum_r(r+1)^2w_r=k([B^m]+m[AB^{m-1}]).
$$

Cauchy–Schwarz gives a lower bound on $\sum_r w_r$. Substitution of the [binomial coefficients](FirstHitRows.lean) yields the displayed bound on the missing count. Lean does the calculation with natural numbers.

For the opposite inequality on the first row, set $X=0$ in $D_r$. Only ordinary and forward steps remain, and each has exactly $N$ site choices from every state. Dropping the final singleton condition yields [the upper bound](FirstHitAxis.lean) $D_r(0,Y)\le N^{r+1}(1+Y)^r$. Extracting the first power of $X$ in the same balance now gives $R_{1j}\ge 1-j/k$.

## Verification

The [audit](FirstHitAudit.lean) checks 51 statements. The [kernel replay](records/replay.log) checks 88 declarations across ten new modules. Lean indexes the ring by $n=N-3$. With the base library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/firsthit/check.py
~~~
