# First returns to a single occupied site

[Walk](HitKernel.lean) · [Renewal inequalities](HitRenew.lean) · [Critical weight](HitTotal.lean) · [Probability law](HitLaw.lean) · [Finite error](HitLimit.lean) · [Comparison](HitTest.lean) · [Kernel replay](records/replay.log)

Fix $N=n+3$ and $0<\alpha<1/2$. Put $r=1-2\alpha$. There is a probability distribution $L_{\alpha,N}$ on the nonnegative integers defined by paths that start and end with a single occupied site and have no such intermediate state. The optimal exponential upper bound on this distribution converges to $1-2e(\alpha)$, where $e$ is the periodic ground-energy density.

Let $p$ be the first zero of $e$. A single transition is equivalent to the **absence** of a $\beta\in(p,1/2)$ and a constant $b>1$ with the following property. For every sufficiently large $N$, and then every sufficiently large $k$ depending on $N$,

$$
 b^{2k} L_{\beta,N}(2k)<L_{p,N}(2k).
$$

[Lean proves the equivalence](HitTest.lean). Whether such a separation can occur remains open.

## A probability law from the walk

The states are odd subsets of a periodic ring. Use the symmetric [walk matrix](HitBridge.lean) $K$ with the following weights, summed over all $N$ choices of site $i$. A flip toggles the two sites $i+1,i+2$.

| State of $i$ | Stay | Flip |
| --- | --- | --- |
| Occupied | $0$ | $(1-r)/N$ |
| Empty | $(1-r)(1+r)/N$ | $(1-r)r/N$ |

This matrix has nonnegative entries. Its row sums can differ from one. Write $\rho=1-2E_N(\alpha)/N$ for its largest eigenvalue. Use $S$ for the indicator vector of the singletons, $h$ for the constant vector of ones and $M=2^{N-1}$. Let $p_j=(K^j S)(\{0\})$ and $m_j=h^\top K^j h/M$. By [translation symmetry](HitShift.lean), $p_j$ is the weight of paths from any fixed singleton to all singletons at step $j$.

[The finite identity](HitVisits.lean) $m_{j+1}+r^2p_j=m_j$ and the [mass estimate](HitTail.lean) $0\le m_j\le 2\rho^j$ give $\sum_{j\ge0}p_j=1/r^2$ since $\rho<1$.

Let $t_l$ be the total weight of paths from a fixed singleton to the set of singletons for the **first time after departure** at step $l\ge1$. A one-step path ending in this set counts, including a stay. For $b\ge1$ define

$$
 G_b(k)=\sum_{0\le j<k} b^j p_j,\qquad F_b(k)=\sum_{1\le l\le k} b^l t_l.
$$

The [renewal inequalities](HitRenew.lean) bound the terms obtained by splitting at the first return.

$$
1+G_b(m)F_b(k)\le G_b(m+k+1),\qquad G_b(k+1)\le1+G_b(k)F_b(k).
$$

In particular $F_1(\infty)=1-r^2$. At any $b\ge1$, the [criticality test](HitRadius.lean) gives $b\rho\le1$ exactly when all $F_b(k)\le1$. If $b\rho=1$ then $F_b(k)$ tends to one. [Counting one-step returns](HitLoop.lean) gives $t_1=1-r^2-(1-r)^2/N$. Consequently

$$
 L_{\alpha,N}(j)=\frac{N}{(1-r)^2}\, t_{j+2},\qquad
 \sum_{j\ge0} L_{\alpha,N}(j)=1.
$$

The Lean definition `term α n j` represents $t_{j+1}$.

## Extracting the exponential rate

Let $P$ set the singleton coordinates to zero and put $v_j=(PK)^j PKS$. Splitting paths and reversing one part [gives](HitBridge.lean)

$$
 (1-r)^2 L(i+j)=v_i^\top v_j.
$$

Write $x$ for the least $y\ge0$ such that $L(j)\le y^j$ for every $j$. This bound is [attained](HitRate.lean) and $0\le x\le\rho$. If $0\le y<x$, then [eventually](HitEven.lean) $L(2k)>y^{2k}$ for every large $k$. Indeed $L(j)^2\le L(2j)$, so an even term must violate the bound. At the first such term the ratio to its predecessor exceeds $y^2$. Cauchy–Schwarz gives $L(2k+2)^2\le L(2k)L(2k+4)$, propagating the strict inequality.

For $x<\rho$ use the geometric bound at $b=1/\rho$ in $F_b(\infty)=1$. This yields

$$
 (\rho-t_1)(\rho-x)\le\frac{(1-r)^2}{N}.
$$

Testing on the constant vector gives $\rho\ge1-r^2$. Therefore $X=\max(1-r^2,x)$ [satisfies](HitEstimate.lean) $0\le\rho-X\le(1-r)/\sqrt N$. One can eliminate the maximum. A path can enter a specific triple, stay there using one of the $N-3$ empty sites at each step, and then reverse the first flip. This [bounds the rate](HitHold.lean) by $x\ge(1-r^2)(N-3)/N$. Hence

$$
 0\le\rho-x\le\frac{2\alpha}{\sqrt N}+\frac3N,\qquad
 |x-(1-2e(\alpha))|\le\frac{2\alpha}{\sqrt N}+\frac7{2N}.
$$

The [second inequality](HitLimit.lean) uses the [two-sided ring error](../tilt/TiltError.lean) $|E_N-Ne|\le1/4$.

## Separation at equal lengths

If $e(\beta)>0$, [a single number](HitTest.lean) $0<y<1$ bounds $L_{\beta,N}(j)\le y^j$ at **all** sizes and lengths. The limit gives a bound for large sizes, and the strict inequality $\rho<1$ handles the remaining sizes. Choose $1<b<1/y$. Since $e(p)=0$, the rate at $p$ tends to one. Eventually $L_{p,N}(2k)>(by)^{2k}$ in the stated order of limits. Conversely, if $e(\beta)=0$, the same lower bound at $\beta$ with base $1/b$ makes $b^{2k}L_{\beta,N}(2k)>1$ eventually. This rules out separation.

## Verification

The [audit](HitAudit.lean) covers 130 theorems. The [kernel replay](records/replay.log) covers 875 declarations across 63 modules. With the base library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/hit/check.py
~~~
