# An exact identity for the loss in one step

[Polynomial identity](ReturnCounts.lean) · [First four comparisons](ReturnStrict.lean) · [Direct calculation](compare.py) · [Replay record](records/replay.log)

For the [marked paths](../survival/README.md) on a periodic chain with $N\ge 3$ sites, let $P_k(s)=\sum_j c_{k,j}s^j$ count all paths of length $k$. Define $D_k(s)=\sum_j d_{k,j}s^j$ by requiring exactly one occupied site at the start and exactly one at the end. These two sites can differ. Write $M=2^{N-1}$.

[balance_poly](ReturnCounts.lean) proves an identity in $\mathbb N[s]$ for every size and length.

$$
N(1+s)^2 P_k(s) = P_{k+1}(s) + M s^2 D_k(s).
$$

The names in Lean are in the namespace `Theory.KitaevPauli.Ring.Returns`. Its size argument is $n=N-3$. In particular, the rightmost term has a direct counting interpretation even when there is no hypothesis about a phase transition.

## Four unconditional comparisons

For $0\le j\le k$, let $r_{k,j}=(2k-j)c_{k,j}-(j+1)c_{k,j+1}$. Extend the counts by zero past $k$. The theorem [initial_comparisons](ReturnStrict.lean) gives

$$
r_{k,0}=0,\qquad r_{k,j}>0\quad(1\le j\le \min(3,k)).
$$

For the [adjacent-count criterion](../survival/SurvivalOrder.lean) it therefore suffices to check $4\le j<k=N^2$ at arbitrarily large sizes. This remaining assertion is open. The shorter lengths $k\le 4$ satisfy the criterion for every size.

### Proof of the count bounds

Set $a_k=c_{k,0}=MN^k$ and $f_{k,j}=Md_{k,j}$. [ReturnInitial](ReturnInitial.lean) gives $c_{k,1}=2k a_k$ and $d_{0,0}=N$. Each ordinary choice has a marked copy, and a marked move offers at most three choices at a specified site. The [induction on moves](ReturnGrowth.lean) gives

$$
k f_{k,0}\le f_{k,1}\le 3k a_{k+1},\qquad (k-1)f_{k,1}\le 2f_{k,2}.
$$

Taking adjacent differences in the polynomial identity yields the following [three recurrences](ReturnSlope.lean).

$$
\begin{aligned}
r_{k+1,1} &= N r_{k,1}+2f_{k,0},\\
r_{k+1,2} &= N(r_{k,2}+2r_{k,1})+3f_{k,1}-2k f_{k,0},\\
r_{k+1,3} &= N(r_{k,3}+2r_{k,2}+r_{k,1})+4f_{k,2}-(2k-1)f_{k,1}.
\end{aligned}
$$

The first two give $r_{k,1}\ge 2a_k$ and $r_{k,2}\ge 4(k-1)a_k$ for $k\ge1$. In the third, the terms involving $f$ have sum at least $-f_{k,1}\ge -3k a_{k+1}$. Thus $r_{k+1,3}\ge N r_{k,3}+(5k-6)a_{k+1}$ for $k\ge2$. Starting from $r_{2,3}=0$ proves [strict positivity](ReturnPositive.lean).

## Why the identity holds

Choose $0<\alpha\le 1/2$ and $s=(1-2\alpha)/(2\alpha)$. Write $K$ for one step in the real gauge, $H$ for the full Hamiltonian and $Q$ for the charge with $Q^2=2H$. The [lift](ReturnKernel.lean) $L$ embeds a real vector on odd configurations into the full register with its gauge signs. In this notation,

$$
H L v = \tfrac{N}{2}L v - 2\alpha^2 L K v .
$$

Let $b$ be the vacuum, $\mathbf1$ the all-ones vector, $q$ the indicator of single occupation and $U$ the unnormalized [duality](../single/RingTransform.lean). It commutes with $Q$ and has square $M I$. The [vacuum formulas](ReturnVacuum.lean) give

$$
U b=L\mathbf1,\quad Qb=(1-2\alpha)Lq,\quad
b^* U L v=\sum_x v_x,\quad b^* Q L v=(1-2\alpha)q^\top v .
$$

Since $Q U$ commutes with $H$, it [exchanges](ReturnExchange.lean) $L K^k\mathbf1$ for $M(1-2\alpha)L K^k q$. Applying $b^*Q$ gives

$$
N P_k - 4\alpha^2 P_{k+1} = M (1-2\alpha)^2 D_k.
$$

Divide by $4\alpha^2$. The [real identity](ReturnBalance.lean) holds for all $s\ge0$, an infinite set, so the two integer polynomials agree.

## Verification

The [axiom audit](ReturnAudit.lean) covers 66 statements. The [independent replay](records/replay.log) verified 418 declaration types in 25 modules, including the 15 prerequisites. The proof uses no finite tables.

The optional [Python check](compare.py) counts both families directly in the full state space. It checks 8,358 coefficient identities over $3\le N\le9$ and $0\le k<N^2$, and compares every coefficient of $P_{N^2}$ with the [orbit calculation](../pathgap/records/counts.txt).

From the project root with the base library built and Python 3.10 or later, run

~~~sh
d=extensions/returns
nice -n 10 python3 -B "$d/compare.py" extensions/pathgap/records/counts.txt > /tmp/b28-returns.log
diff -u "$d/records/compare.log" /tmp/b28-returns.log
nice -n 10 lake env python3 -B "$d/check.py"
~~~
