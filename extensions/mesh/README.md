# Nested covers of the zero set and a bound on the height of any return

[Closed-cell bounds](MeshBounds.lean) · [Nested grids](MeshRefine.lean) · [Integer inequality](MeshLength.lean) · [First failure](MeshFirst.lean) · [Height bound](MeshReturn.lean) · [Kernel replay](records/replay.log)

Consider the [sparse grid test](../probe/README.md) on $[11/24,1/2]$. Each row $m\ge1$ uses one ring with $36m^2$ sites and samples $\beta_j=1/2-j/(24m)$ for $0\le j\le m$. Let $G_m$ be the set of passing indices. Define

$$
J_m=\max G_m,\qquad H_m=J_m+1-|G_m|.
$$

Thus $H_m$ counts failed tests before the last pass. Index zero always passes. All these quantities can be defined by finite integer arithmetic.

## One row bounds the energy throughout a cell

Take any point $\alpha$ in the window with $|\alpha-\beta_j|\le1/(48m)$. Then

$$
\begin{aligned}
j\in G_m&\implies e(\alpha)<\frac{81}{200m^2},\\
j\notin G_m&\implies e(\alpha)>\frac{9}{800m^2}.
\end{aligned}
$$

Both conclusions hold at the midpoint between adjacent samples. The upper threshold is exactly 36 times the lower one. Thus if two closed cells meet in the window and the finer sample passes on a row $k\ge6m$, the coarser sample must pass on row $m$.

Let $U_m$ be the union of passing cells, with each cell open at the left, closed at the right and allowed to extend outside the window. The same inclusion holds at the outer edges. Hence

$$
U_k\subseteq U_m,\qquad m|G_k|\le k|G_m| \quad (k\ge6m).
$$

For any fixed $m\ge1$ the intersection of the nested sets $U_{6^r m}$ for $r=0,1,\ldots$ is exactly the zero set in the window. In particular $|G_{6m}|\le6|G_m|$.

At a fixed $\alpha$ use the [nearest sample](../probe/ProbeRound.lean), resolving ties by the larger index. A first failing row exists exactly when $e(\alpha)>0$. Its index $m$ is at least 3. Combining the failure with the pass on the preceding row gives

$$
\frac{9}{800m^2}< e(\alpha)<\frac{81}{200(m-1)^2}.
$$

The [elementary bound](../../Kitaev/Modulus.lean) $e(\alpha)\le(1-2\alpha)^2/2$ improves the upper estimate for small $m$. Together they put $e(\alpha)$ within a factor of 43 of the lower endpoint. Every row from $6m$ onward fails.

## One row bounds all positive returns

Let $p$ be the first zero, with $p\ge11/24$. For every $m\ge1$ and every $\alpha\in[p,1/2]$,

$$
\boxed{968m^2 e(\alpha)<(H_m+21)^2.}
$$

In particular a positive return of height $b$ would force $H_m>22m\sqrt{2b}-21$ on **every** row. This finite bound complements the [limit for the total length of the returns](../probe/ProbeOmitted.lean).

To prove it, the nearest index to $p$ passes, so the nearest index to $\alpha$ is at most $J_m$. [Bracket this index](MeshGap.lean) by two consecutive passing indices, allowing equality when the index itself passes. The gap is at most $H_m+1$. One of the two samples therefore satisfies

$$
|\alpha-\beta_j|\le\frac{H_m+1}{48m}.
$$

The [cover argument](MeshCover.lean) includes the two half cells at the edges. At a passing sample $m\sqrt{2e(\beta_j)}<5/6$. The charge comparison now gives

$$
\frac{11}{24}m\sqrt{2e(\alpha)}
\le \beta_j m\sqrt{2e(\alpha)}
\le \alpha m\sqrt{2e(\beta_j)}+m|\alpha-\beta_j|
<\frac5{12}+\frac{H_m+1}{48}.
$$

Squaring proves the bound. The open question is whether $H_m/m$ tends to zero. This would exclude every positive return.

## Where the cell constants come from

The [central test](../central/README.md) at $\beta$ on $N$ sites has two implications.

* A failure requires $N\ge162$. The mark count would have to exceed $27N$ while remaining at most $(2N^2+1)/12$.
* A failure also requires $E_N(\beta)>99/100$. Indeed, at a smaller or equal energy the [walk mass](MeshBudget.lean) is at least $(2/15)^N$. The [size inequality](MeshSize.lean) $N^2+1\le(16/15)^N$ gives a piece of mass at least $8^{-N}$. The copy argument for the central test then guarantees a pass.

Using the [quarter bound](../tilt/README.md) in both directions gives the [bulk estimates](MeshFail.lean)

$$
\text{failure}\ \implies Ne(\beta)>37/50,\qquad
\text{pass}\ \implies Ne(\beta)<25/2.
$$

For $|\alpha-\beta|\sqrt N\le1/8$ and $N\ge144$, one has $43/44\le\alpha/\beta\le45/44$. The charge comparison gives

$$
\left|\sqrt{2Ne(\alpha)}-\frac{\alpha}{\beta}\sqrt{2Ne(\beta)}\right|
\le\frac1{8\beta}\le\frac3{11}.
$$

Thus [a failure gives](MeshRadii.lean) $\sqrt{2Ne(\alpha)}>9/10$ and a pass gives $\sqrt{2Ne(\alpha)}<27/5$. For $N<144$ the elementary bound suffices. Substitute $N=36m^2$ to obtain the cell estimates.

## Verification

The Lean namespace is `Theory.KitaevPauli.Ring.Probe.Mesh`. The independent replay checks 984 declarations across 86 modules, including the dependencies. The axiom audit covers 48 new theorems.

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/mesh/check.py
~~~
