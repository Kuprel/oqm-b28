# A multinomial lower bound from products of spin signs

[Signs](UntouchedCharacter.lean) · [Three moves](UntouchedStep.lean) · [Propagation](UntouchedPropagation.lean) · [Positivity](UntouchedPositive.lean) · [Multinomial bound](UntouchedFree.lean) · [Comparisons](UntouchedRegion.lean) · [Replay](records/replay.log)

Consider the [two directions of a marked move](../duo/README.md) on a ring of $N=n+3$ sites. Let $c_{ij}$ count all paths with $i$ forward and $j$ reverse marks among $k$ steps. With $M=2^{N-1}$, put $b_{ij}=MN^k\binom ki\binom kj$ and $R_{ij}=c_{ij}/b_{ij}$ for $0\le i,j\le k$.

For $k<N$ the [multinomial theorem](UntouchedFree.lean) gives

$$
 MN^k\binom ki\binom{k-i}j \ \le\ c_{ij}\ \le\ b_{ij}.
$$

The lower bound amounts to counting one path per initial state, choice of sites and assignment of marks to disjoint sets of steps. This is a statement about the sum. A reverse step can have zero choices at a particular state.

## Comparing adjacent rows

For $2\le k<N$ and $0\le i<k$, $0\le j\le k$, Lean proves [the comparison](UntouchedRegion.lean)

$$
 R_{i+1,j}\le R_{ij}
 \quad\text{if}\quad
 N i^2\max(j-1,0)+i(k-i-1)(k-j)\le N(k-1).
$$

For $i\ge 1$ a [simpler sufficient range](UntouchedRange.lean) is $2i^2\max(j-1,0)+1\le k$ and $2ik\le N$. For example, each $m\ge 1$ permits every $i,j$ from $1$ through $m$ at $k=2m^3+1$, $N\ge 2mk$. These comparisons do not yet control walks of length $N^2$ in the [single-transition test](../duo/README.md).

The two binomial factors in $b_{ij}$ allow an intersection between the sets of steps. The [bound by one distinguished collision](UntouchedCollision.lean) gives $k(1-R_{ij})\le ij$. The [upper bound from singleton paths](../firsthit/README.md) gives $kR_{i+1,j}\le k-ij$ in the displayed range when $j>0$. When $j=0$ both ratios are one.

## Sign calculation

For $S$ a set of sites, write $\chi_S(u)=(-1)^{\#\{\text{occupied sites in }S\}}$. At length zero the sum over all odd configurations is $M$ for the empty set, $-M$ for the full ring and zero otherwise. For a nonempty proper set one can flip any one site in $S$ and one outside it to pair the two signs.

Weight a path by $\chi_S$ at its start, keeping both counts. Inspect its first step, using the site $v$ whose ordinary move flips $v+1,v+2$ when occupied. The directed moves use $v+1$ as their control. Write $S\triangle a$ for toggling membership of $a$.

| Number of $v+1,v+2$ in $S$ | Ordinary | Forward | Reverse |
| --- | --- | --- | --- |
| Even | $S$ | $S$ and $S\triangle(v+1)$ | $S$ |
| Odd | $S\triangle v$ | No term | $S\triangle(v+1)$ |

Each entry lists the signs to sum over the remaining path. The two forward terms in the even case add on configurations empty at $v+1$ and cancel on occupied configurations. The [step identity](UntouchedCounts.lean) also reindexes the stationary choices by one site.

Every term has coefficient one, and the set grows by at most one site. Thus if $|S|+k<N$, no branch of the calculation can reach the negative initial term. Starting with $S$ empty, retain the empty set for every choice at every step and drop the other nonnegative contributions. This gives the polynomial $MN^k(1+X+Y)^k$ and its coefficients yield the lower bound.

## Verification

The [audit](UntouchedAudit.lean) covers 38 statements. The [kernel replay](records/replay.log) checks 85 declarations in nine new modules. From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/untouched/check.py
~~~
