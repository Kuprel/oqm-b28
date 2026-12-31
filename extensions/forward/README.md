# Six adjacent comparisons for every size and length

[Main theorem](ForwardConclusion.lean) · [Proof at index 4](ForwardFour.lean) · [Proof at index 5](ForwardFive.lean) · [Replay](records/replay.log)

Fix a ring of $N\ge3$ sites and a path length $k\ge0$. Count the [marked paths](../survival/README.md) with $j$ marked steps. Let $c_{k,j}$ count all such paths and $d_{k,j}$ count those with just one occupied site at each end. Both counts are zero for $j>k$. The two endpoint sites can differ.

[Theorem `first_six`](ForwardConclusion.lean) gives

$$
c_{k,1}=2k c_{k,0},\qquad
(j+1)c_{k,j+1} < (2k-j)c_{k,j}\quad (1\le j\le\min(5,k)).
$$

This proves the [adjacent-count condition](../survival/SurvivalOrder.lean) through length six for every ring size. For a single transition it suffices to establish the weak inequalities at $6\le j<k=N^2$ for arbitrarily large $N$. This last step remains open.

## Proof

The earlier [return identity](../returns/README.md) gave the comparisons through index three. Extending the argument needs an estimate on the unmarked return probability using earlier lengths. We also count the additional marked moves separately.

### Two useful normalizations

Write $a_k=2^{N-1}N^k=c_{k,0}$ and set

$$
R_j(k)=\frac{(2k-j)c_{k,j}-(j+1)c_{k,j+1}}{a_k},
\qquad
D_j(k)=\frac{d_{k,j}}{N^{k+1}}.
$$

Use $\Delta R_j=R_j(k+1)-R_j(k)$, dropping the argument $k$ on the right. The [normalized recurrence](ForwardScale.lean) is

$$
\begin{aligned}
\Delta R_1 &= 2D_0,\\
\Delta R_j &= 2R_{j-1}+R_{j-2}+(j+1)D_{j-1}-(2k+2-j)D_{j-2}\qquad(j\ge2).
\end{aligned}
$$

The ordinary step matrix $A$ divided by $N$ is symmetric and stochastic. Denote the normalized matrix by $T$. For the indicator $q$ of a single occupation, $D_0(k)=q^\top T^kq/N$. Thus for $2i\le k$,

$$
D_0(k) = (T^iq)^\top T^{k-2i}(T^iq)/N \le D_0(2i).
$$

The [even-length bound](ForwardEven.lean) follows from the Rayleigh quotient. At least half the lengths below $k$ are even, so [summing the first recurrence](ForwardHistory.lean) yields $kD_0(k)\le R_1(k)$. In particular we never need monotonicity of the return probabilities between consecutive lengths.

### Separating two ways to mark a step

Each ordinary move has a marked copy. At an empty site there are two further marked choices, one idle and one jump. In the normalized singleton count, let $e_i$ be the weight of paths making exactly $i$ of these extra choices with every other step ordinary. Choosing which other steps to mark gives

$$
D_j=\sum_{i=0}^j \binom{k-i}{j-i}e_i,\qquad e_0=D_0,\quad
0\le e_i\le 2^i\binom{k}{i}.
$$

Terms with $i>k$ are omitted. Lean only needs this expansion through degree four with the upper bounds through degree two. [The expansion](ForwardExpand.lean) is preserved under [summing the possible moves](ForwardMove.lean).

### Lower bounds at indices two and three

For $k\ge2$ the recurrences give $\Delta R_2=2R_1+kD_0+3e_1$ and

$$
\Delta R_3=2R_2+(R_1-kD_0)+(2k-3)e_1+4e_2\ \ge\ 2R_2.
$$

At least two thirds of the sites are empty on a single occupation, so [ordinary idle moves](ForwardIdle.lean) give $D_0(1)\ge2/3$. For the initial values let $B$ be the marked step matrix. The total of $B$ is $2a_1$. By symmetry and [Cauchy–Schwarz at the midpoint](ForwardTop.lean), $c_{2k,2k}/a_{2k}\ge(c_{k,k}/a_k)^2$. Each step has at least one marked choice at any specified site. Applying these facts at small lengths gives the [starting bounds](ForwardStart.lean)

$$
R_2(2)\ge8,\quad R_4(4)\ge64,\quad R_5(5)\ge80.
$$

[Induction](ForwardGain.lean) now gives, for $k\ge2$,

$$
R_1\ge10/3,\quad
R_2\ge (k-1)\max(R_1,20/3),\quad
R_3\ge (k-1)(k-2)\max(R_1/2,20/3).
$$

### The two new comparisons

Substitute the expansion into $\Delta R_4$. The term from unmarked returns is $-k(k-1)(k+4)D_0/6$. Using $kD_0\le R_1$ and the last two bounds gives, for $k\ge4$,

$$
\Delta R_4\ \ge\ \tfrac53 R_3+\tfrac12(k-1)(k-6)e_1.
$$

The last term costs at most 24 at $k=4$ and 20 at $k=5$. After that it is nonnegative. We obtain $3R_4(5)\ge320$, $R_4(6)\ge220$, and, writing $F=(k-1)(k-2)(k-3)$,

$$
6R_4\ge F R_1\quad(k\ge4),\qquad 5R_4\ge18 F\quad(k\ge6).
$$

At index five the same expansion and $e_1\le2k$ give, for $k\ge5$,

$$
\begin{aligned}
12\Delta R_5\ \ge\ &24R_4+12R_3-k(k-1)(k-2)(k+3)D_0\\
&-36k(k-1)(k-2)+12(k-6)(k-2)e_2.
\end{aligned}
$$

For $k=5$ use $e_2\le40$ to get $3R_5(6)\ge100$. The increment at $k=6$ is strictly positive by direct substitution of the bounds. For $k\ge7$ the estimates on $R_1,R_3,R_4$ give

$$
12\Delta R_5 \ge 18R_4-36k(k-1)(k-2)
\ge \tfrac{36}{5}(k-1)(k-2)(4k-27)>0.
$$

This proves strict positivity of both differences wherever required.

## Verification

The namespace is `Theory.KitaevPauli.Ring.Forward`. In Lean the size parameter is $n=N-3$. The [audit](ForwardAudit.lean) checks 69 statements. The independent [kernel replay](records/replay.log) verified 658 declaration types in 45 modules, including 33 prerequisites. No finite table or numerical estimate enters these proofs.

From the project root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/forward/check.py
~~~
