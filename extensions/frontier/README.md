# Two integer sequences locate the first zero and the last return

[Bounds](FrontierBounds.lean) · [Limits](FrontierLimit.lean) · [Overlap](FrontierOverlap.lean) · [Integer criterion](FrontierInteger.lean) · [Kernel replay](records/replay.log)

Let $p$ be the first zero of the limiting energy density on $[0,1/2]$ and let

$$
q=\sup\{\alpha\in[0,1/2]\mid e(\alpha)>0\}.
$$

Continuity gives $p\le q$, and $e=0$ throughout $[q,1/2]$. A single transition is exactly the equality $p=q$. These facts are [proved in Lean](FrontierFinal.lean). The limits below use $p>11/24$, a weaker assumption than the [proved lower bound](../below/InsetRidgeBracket.lean). The proof takes that inequality as a hypothesis so that the short replay can run independently of the large computation.

## Two indices

For $N\ge3$ put $k=N^2$, $D=4k+2$ and $M=\lfloor(2k+1)/12\rfloor$. Classify each integer $0\le j\le M$ by the [one-coefficient test](../central/README.md). Call $j$ a pass when

$$
2^{32N}c_{k,j}\ge N^k\binom{2k}{j}
$$

and a failure otherwise. The counts come from the [odd-occupation walk](../survival/README.md) with unrestricted endpoints. Let $J$ be the last pass and $I$ the first failure, taking $I=M+1$ when every index passes. Index zero always passes.

The following two rational numbers are strict lower bounds at every size. Each converges to the quantity it bounds.

$$
L_N=\frac12-\frac{J+1}{D}<p,\qquad
R_N=\frac12-\frac{I}{D}<q,\qquad
\lim_{N\to\infty}L_N=p,\qquad
\lim_{N\to\infty}R_N=q.
$$

## Why the limits hold

Write $u_j=1/2-j/D$. The index for a coupling in $[11/24,1/2]$ is $j$ exactly when $u_{j+1}<\alpha\le u_j$. The [grid proof](FrontierGrid.lean) includes the ties.

* The cell containing $p$ always passes. Its open lower endpoint is at least $L_N$, proving $L_N<p$. Conversely every passing cell has $Ne(u_j)<13$. On any closed subinterval ending strictly below $p$, the continuous density has a positive minimum. Thus all passing endpoints eventually lie above $p-\varepsilon$ for every fixed $\varepsilon>0$. The cell width tends to zero.
* When there is a failure, $R_N$ has positive density, so $R_N<q$. The sentinel value also gives $R_N<q$ because it lies below $11/24$. For any $\alpha$ of positive density in the window, every size with $N e(\alpha)\ge13$ fails at $\alpha$. Then $R_N\ge\alpha$. Such points approach $q$ from below.

## A condition for a single transition

Since $I\le J+1$, the integer $W_N=J+1-I$ is nonnegative. It counts the cells from the first failure through the last pass, inclusive. It is zero exactly when the passing indices form an initial segment. In general

$$
\frac{W_N}{4N^2+2}=R_N-L_N\longrightarrow q-p.
$$

The limit measures the full distance from the first zero to the last boundary of positive density. It includes any intervening intervals of zero density. The [earlier count test](../pathgap/README.md) measures the widest single gap.

Writing $n=N-3$, the [integer criterion](FrontierInteger.lean) for a single transition is

$$
\forall d\ge1\quad \exists n\ge d\quad d W_{n+3}<4(n+3)^2+2.
$$

All quantifiers here are over integers. Equivalently, for each fixed positive $d$ the inequality holds for every sufficiently large $n$. The criterion allows some failures before later passes. Establishing it for unbounded $d$ remains open.

## Verification

The namespace is `Theory.KitaevPauli.Ring.Frontier`. The audit checks [56 theorems](FrontierAudit.lean). The independent replay covers 682 declarations across 50 modules including 43 prerequisites.

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/frontier/check.py
~~~
