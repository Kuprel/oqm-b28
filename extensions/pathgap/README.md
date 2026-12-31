# A gap criterion for a single transition

[Equivalence](PathGapLimit.lean) · [Integer definitions](PathGapSteps.lean) · [Selection rule](PathGapScore.lean) · [Counts](records/counts.txt) · [Results](records/selected.log) · [Lean replay](records/replay.log)

The least zero $p$ of the limiting energy density $e$ is positive. Whether $e$ vanishes on the entire interval $[p,1/2]$ is open. The equivalence below expresses this question using integers from a [walk on a ring](../survival/README.md). Its proof in Lean takes only the least-zero property and positivity of $p$ as hypotheses.

## Integer statement

Choose $N\ge3$, put $k=N^2$ and $D=2k$. Write $c_j$ for the number of paths of length $k$ with exactly $j$ marked steps, including all odd starting configurations and all endpoints. Select $0\le j\le k$ if

$$
8^N c_j\, j^j(D-j)^{D-j}\ \ge\ N^kD^D .
$$

Here $0^0=1$. The index zero is always selected. Let $G_N$ be the largest difference between successive selected indices, or zero if there is just one. The distance from the last selected index to the end of the table is irrelevant.

The following statements are equivalent.

1. $e(\alpha)=0$ throughout $[p,1/2]$.
2. For each positive integer $d$, there are arbitrarily large $N$ with $dG_N<4N^2$.
3. For each positive integer $d$, all sufficiently large $N$ satisfy $dG_N<4N^2$.

The last statement says $G_N=o(N^2)$. In Lean, [Gaps](PathGapSteps.lean) requires that each positive selected $j$ have some smaller selected $i$ with $d(j-i)<4k$. This is equivalent to the bound on $G_N$. [interval_iff_shrink and interval_iff_eventually](PathGapLimit.lean) give the two equivalences. The Lean size index is $n=N-3$.

## Two limits without the single-transition hypothesis

Let $J_N$ be the last selected index. Let $\Delta$ be the greatest possible length of an open interval of positive density bounded by zeros. Use zero when there is no such interval. Then

$$
p = \lim_{N\to\infty}\left(\frac12-\frac{J_N}{4N^2}\right),
\qquad
\Delta = \lim_{N\to\infty}\frac{G_N}{4N^2}.
$$

The [first limit](PathGapEdge.lean) recovers the least zero. For the [second limit](PathGapSignal.lean), [both approximations](PathGapScope.lean) below show that the finite sets of selected centers converge to the entire zero set in Hausdorff distance. The [widest gap](PathGapWidth.lean) can change by at most twice that distance. Indeed if the distance is below $\varepsilon$, a gap $(a,b)$ longer than $2\varepsilon$ in one set leaves $(a+\varepsilon,b-\varepsilon)$ empty in the other. There are points near both endpoints, so the second set has a gap of length at least $b-a-2\varepsilon$. Exchange the sets for the opposite inequality.

The normalized [integer gap](PathGapDiscrete.lean) is exactly this width for the selected centers. A [maximum exists](PathGapMaximum.lean) because possible endpoint pairs form a closed subset of the square of the compact zero set. If $\Delta>0$, the density is strictly positive throughout an interval of length $\Delta$ with zeros at both ends.

## Why gaps detect the zero set

For $0<\alpha\le1/2$, put $q=1-2\alpha$. Each count has a preferred coupling $a_j$ and a contribution $m_j$ to the [normalized path sum](PathGapTerms.lean).

$$
a_j=\frac12-\frac{j}{4k},\qquad
m_j(\alpha)=\frac{c_j}{N^k}q^j(1-q)^{D-j},\qquad
Z(\alpha)=\sum_{j=0}^k m_j(\alpha).
$$

Selection is exactly $m_j(a_j)\ge 8^{-N}$. There are two uniform estimates.

* **Every zero is close to a selected center.** If $e(\alpha)=0$, then at every $N$ some selected $j$ satisfies $16N|\alpha-a_j|^2<3$.
* **Every selected center has small density.** For each such $j$, $N e(a_j)<9/4$.

For the first estimate, the [surface bound](../surface/SurfaceRing.lean) at any zero gives $E_N\le\alpha^2\le1/4$ for the total ring energy. Thus $(1-2E_N/N)^N\ge1/2$ by Bernoulli's inequality. The [path sum bounds](PathGapSize.lean) give $2^{-N}\le Z(\alpha)$ and $Z(a_j)\le2^N$. Since $k+1\le4^N$, at least one term at $\alpha$ reaches $8^{-N}$. A [calculus estimate](PathGapPeak.lean) gives

$$
m_j(\alpha)\exp(16N^2|\alpha-a_j|^2)\le m_j(a_j).
$$

This proves selection and [the distance bound](PathGapScore.lean), since $16<\exp(3)$.

For the second estimate, selection implies $8^{-N}\le Z(a_j)$. At an interior center the upper bound on $Z$ gives $1/16\le (1-2E_N/N)^N\le\exp(-2E_N)$. Therefore $E_N<3/2$, and the [finite-size error](../../Kitaev/SpinEstimate.lean) is below $3/4$. The endpoint $1/2$ has zero density. This proves [the density bound](PathGapEnergy.lean).

For $2\Rightarrow1$, start from a center close to $p$ and follow selected centers in increasing order to $1/2$. The spacing is at most $G_N/(4k)$. Hence every intermediate point can be approximated arbitrarily well along unbounded sizes. The second estimate and continuity imply zero density there.

For $1\Rightarrow3$, fix $\varepsilon=1/d$. All selected centers eventually exceed $p-\varepsilon/2$ by compactness and the second estimate. For each selected center $a<1/2$, either $1/2$ is within distance $\varepsilon$, or $a+\varepsilon/2$ is in the zero interval. In the latter case the first estimate gives a selected center within $\varepsilon/2$ of that point for all sufficiently large $N$, uniformly in $a$. The next center is therefore less than $\varepsilon$ away. The implication $3\Rightarrow2$ is immediate.

## Reproducibility

For $3\le N\le 22$ the selected indices are consecutive, so $G_N=1$. At $N=22$ the final selected index is 333. These finite checks do not prove the asymptotic condition. The [table](records/counts.txt) lists $N$ followed by $c_0$ through $c_k$ on each line. The [script](selected.py) also reports whether the stronger adjacent comparisons are strict for $1\le j<k$ and the last positive index at the sign change in the [earlier test](../survival/README.md). Neither comparison is required to evaluate gaps.

With the project built through [Kitaev.Cut.Extremes](../../Kitaev/Cut/Extremes.lean), run from the project root in Bash. The Python check of the supplied table takes only the standard library. Regenerating it uses C++17 and GMP.

~~~sh
d=extensions/pathgap
nice -n 10 python3 -B "$d/selected.py" "$d/records/counts.txt" > /tmp/b28-selected.log
diff -u "$d/records/selected.log" /tmp/b28-selected.log
nice -n 10 c++ -O3 -std=c++17 extensions/survival/tally.cpp -lgmpxx -lgmp -o /tmp/b28-tally
nice -n 10 /tmp/b28-tally --counts {3..22} > /tmp/b28-table.txt
cmp "$d/records/counts.txt" /tmp/b28-table.txt
nice -n 10 lake env python3 -B "$d/check.py"
~~~

### A second way to compute the table

[packed.cpp](packed.cpp) evaluates the path vector at a large power of two, then reads off digits. At each step the number of alternatives at a chosen site is at most four. For $L=N^2+(N\bmod 2)$ choose the digit width $b$ so that

$$
2^b > 2^{N-1}(4N)^{L+2}.
$$

Every coefficient of every total used by the program is smaller than the base. This follows by bounding the number of paths even if all marks are allowed. Hence there are no carries between coefficients.

For $k=u+v$ symmetry gives $P_k=\sum_x (K^u\mathbf1)_x (K^v\mathbf1)_x$. The program splits at the middle, computing only the two vectors one step apart, and weights each product by the size of its rotation orbit. For the count table it uses $(u,v)=(\lfloor k/2\rfloor,\lceil k/2\rceil)$. The option `--all` separately computes the adjacent comparisons for every length from 1 to $N^2$ using the full recurrence. This can take considerably longer.

~~~sh
d=extensions/pathgap
nice -n 10 c++ -O3 -std=c++17 "$d/packed.cpp" -lgmpxx -lgmp -o /tmp/b28-packed
nice -n 10 /tmp/b28-packed --counts {3..22} > /tmp/b28-packed.txt
cmp "$d/records/counts.txt" /tmp/b28-packed.txt
~~~

The entire output agrees with the earlier coefficient-by-coefficient implementation through 18 sites.

### Computing all four records together

The option `--stream` in [packed.cpp](packed.cpp) computes the table, the [walk comparisons](../survival/records/counts.log), the [endpoint fractions at every length](../fraction/records/ratios.log) and the [final two endpoint rows](../endpoint/records/fractions.log) in one pass. For example, to reproduce the last size on a 64-bit system with GMP and sufficient memory, use

~~~sh
nice -n 10 /tmp/b28-packed --stream 22 >/tmp/b28-row 2>/tmp/b28-tests
tail -n 1 extensions/pathgap/records/counts.txt | cmp - /tmp/b28-row
{
  tail -n 1 extensions/survival/records/counts.log
  tail -n 1 extensions/fraction/records/ratios.log
  tail -n 1 extensions/endpoint/records/fractions.log
} | cmp - /tmp/b28-tests
~~~

At step $k$ this version allocates enough whole limbs per digit to represent $2^{N-1}(4N)^k$, including the leading bit. The bound covers every partial sum because the terms are nonnegative. The algorithm processes 16 consecutive degrees at a time. The highest marked coefficient in one block supplies the first coefficient of the next. This allows a block to be overwritten as soon as its update is complete. The program checks that no marked contribution remains after the last block. The column labelled `bits` always gives the width for the fixed-width calculation so the records can be compared directly. At 22 sites the full row and the last two endpoint tests agree with a separate run using the midpoint product.

The [replay](records/replay.log) verified 503 declarations across 34 modules, including thirteen new modules and dependencies from [single](../single/README.md), [survival](../survival/README.md) and [surface](../surface/README.md). The [axiom audit](PathGapAudit.lean) covers all 93 new theorems. The proof is independent of the count table.
