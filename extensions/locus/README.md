# The negative coefficients recover the whole zero set

Let $e(\alpha)$ be the periodic energy density and let $p$ denote its first zero on $[0,1/2]$. Use the [integer vacuum return polynomial](../return/README.md) $P_n$, of degree $L=4n^2$, for $n\ge1$. Mark the indices $i$ where $[t^i]P_n<0$. The index 0 is always marked.

**[Main result](LocusDecision.lean).** The density vanishes throughout $[p,1/2]$ if and only if the largest distance between consecutive marked indices is $o(n^2)$. Take this distance to be zero when there is just one mark. The distance from the final mark to the end of the row is excluded.

In fact, a subsequence suffices. Lean proves the exact equivalence with the following integer statement.

> For every positive integer $d$ and every $k$, there is some $n\ge k$ such that $d(j-i)\le 4n^2$ whenever $i<j$ are consecutive marked indices.

A bound $j-i\le Cn$ on arbitrarily long rows, with a fixed $C$, would therefore suffice. The conjecture allows many sign changes. Proving this gap estimate for unbounded sizes remains open.

## What the marks approximate

Write

$$
x=\frac{t}{3+t}=\frac{1-2\alpha}{1+\alpha},
\qquad \alpha(x)=\frac{1-x}{2+x},
\qquad Z=\{x\in[0,1]: e(\alpha(x))=0\}.
$$

Let $S_n$ consist of all $i/L$ with $i$ marked. [Theorem convergence](LocusConvergence.lean) proves two-sided approximation. For every $\varepsilon>0$, all sufficiently large $n$ satisfy both properties.

* Every point of $Z$ is within $\varepsilon$ of $S_n$.
* Every point of $S_n$ is within $\varepsilon$ of $Z$.

These are the two inequalities for Hausdorff convergence. They hold independently of the number of transitions. The finite estimates underlying them are

$$
\begin{aligned}
x\in Z&\ \Longrightarrow\ \exists y\in S_n,\quad n(x-y)^2<1,\\
y\in S_n&\ \Longrightarrow\quad 2(n+1)e(\alpha(y))\le49 .
\end{aligned}
$$

The [rightmost mark](LocusEndpoint.lean) $J_n$ gives an unconditional limit formula

$$
p=\lim_{n\to\infty}\frac{4n^2-J_n}{8n^2+J_n}.
$$

There is no assertion that the finite fractions bound $p$ on a particular side. For example, in the [16-site calculation](../return/records/packed.log) the first positive index at $n=15$ is $216$ and all earlier coefficients are negative. That gives $J_{15}=215$ and the fraction $137/403$. The separate [certified bounds](../below/README.md) on $p$ are much more precise.

## Why convergence holds

Let $u_i$ be the [normalized coefficient](../return/ReturnProfile.lean) of the return, using $m=n^2$. The [threshold](LocusMark.lean) for a mark is $u_i>4^{-n}$. The [normalized return](LocusMixture.lean) has a binomial expansion with $0\le u_i\le1$,

$$
R_n(x)=\frac{A_{n,n^2}(t)}{B_{n,n^2}(t)}
=\sum_{i=0}^{L} u_i w_i(x),\qquad
w_i(x)=\binom Li x^i(1-x)^{L-i}.
$$

At a zero with $0<x<1$, the [splice estimate](../splice/SpliceBound.lean), the [vacuum overlap](../return/ReturnVacuum.lean) and Bernoulli's inequality give [a margin](LocusMargin.lean) $R_n(x)>(5/12)^n$.

[Exponential tilting](LocusTilt.lean) to the midpoint of $x$ and $i/L$ gives $w_i(x)\le\exp(-L(x-i/L)^2)$. At a distance of at least $1/\sqrt{n}$ this is at most $30^{-n}$. If all marks were that far away, their total contribution would be at most $(L+1)30^{-n}\le6^{-n}$. The unmarked indices contribute at most $4^{-n}$. The sum is at most $(5/12)^n$, [a contradiction](LocusNear.lean). The point $x=0$ is marked directly, and $x=1$ corresponds to positive density.

Conversely, at a marked point $y=i/L$, the [mode inequality](LocusMode.lean) gives $w_i(y)\ge1/(L+1)$. Hence $R_n(y)\ge20^{-n}$. The upper estimate on the vacuum return and the [finite size comparison](LocusEnergy.lean) give $2(n+1)e(\alpha(y))\le49$. By continuity the density has a positive minimum on any nonempty compact subset of $[0,1]$ disjoint from $Z$. All sufficiently long rows avoid that subset.

## From the zero set to gaps

If there is a single transition, $Z$ is the interval from $0$ to $(1-2p)/(1+p)$. The [midpoint argument](LocusGap.lean) rules out any persistent normalized gap.

Otherwise, there is a fixed closed interval $[a,b]$ of positive length strictly inside that range which misses $Z$. All sufficiently long rows have two consecutive marks with $i/L<a<b<j/L$. This gives the other implication and explains why even a subsequence suffices.

## Verification

From the project root with the mathlib cache installed, run

~~~sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/locus/check.py
~~~

The [checker](check.py) compiles 14 modules and 49 project prerequisites in a fresh directory. The [kernel replay](records/replay.log) covers 706 declaration types with zero skips. The [69 axiom lists](records/axioms.txt) contain only `propext`, `Classical.choice` and `Quot.sound`. No finite coefficient data are inputs to the Lean proofs.
