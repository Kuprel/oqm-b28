# A sparse grid measures the zero set

[Sample formula](ProbeGrid.lean) · [Uniform bound](ProbeRows.lean) · [Measure limit](ProbeLength.lean) · [Omissions](ProbeOmitted.lean) · [Integer criterion](ProbeInteger.lean) · [Kernel replay](records/replay.log)

One row of $m+1$ integer comparisons tests the **entire** coupling window $[11/24,1/2]$ on a ring with $N=36m^2$ sites. Here $m\ge1$. Thus the number of comparisons grows as $\sqrt N$. The path count in each comparison can still be very large.

## The row

Take $k=N^2=1296m^4$. For $i=0,\ldots,m$ use the coupling $\beta_i$ and the mark count $j_i$ given by

$$
\beta_i=\frac12-\frac{i}{24m},\qquad j_i=216m^3 i.
$$

A sample passes when the [odd-occupation path count](../survival/README.md) satisfies

$$
2^{1152m^2} c_{k,j_i}\ \ge\ N^k\binom{2k}{j_i}.
$$

The index agrees exactly with the [one-coefficient test](../central/README.md) because $(2k+1)(1-2\beta_i)=216m^3i+i/(12m)$.

For every coupling $\alpha$ within $1/(48m)$ of $\beta_i$ in the window, a pass gives

$$
e(\alpha)<\frac{1}{2m^2}.
$$

A failure proves $e(\alpha)>0$ throughout that same closed interval in the window. Hence $e(\alpha)=0$ exactly when the nearest sample passes for all $m$, or equivalently for arbitrarily large $m$. Either answer to a tie works. The [rounding rule](ProbeRound.lean) picks the larger index.

## What the row counts measure

Write $G_m$ for the set of passing indices, $J_m=\max G_m$ and $H_m=J_m+1-|G_m|$. Index zero always passes. The number $H_m$ counts precisely those failures for which some later sample passes. Let $\lambda$ be Lebesgue measure and $Z$ the set of zeros in the window.

$$
\frac{|G_m|}{24m}\ \longrightarrow\ \lambda(Z).
$$

The left side is an upper bound at every size. In particular, it has an extra allowance for the two end cells, which extend outside the window. If $p$ is the first zero and $p\ge11/24$, then

$$
\frac{J_m+1}{24m}\ \longrightarrow\ \frac12-p,\qquad
\frac{H_m}{24m}\ \longrightarrow\
\lambda\{\alpha\in[p,1/2]\mid e(\alpha)>0\}.
$$

The condition on $p$ follows from the [lower bound](../below/InsetRidgeBracket.lean). It is an explicit hypothesis in the short Lean proof.

A return to positive density gives an open interval of positive length by continuity. Consequently a single transition is [equivalent](ProbeCriterion.lean) to $H_m/m\to0$. The integer formulation is

$$
\forall d\ge1\quad\exists m\ge d\quad d H_m<m.
$$

If there is a second transition, a single positive integer $d$ works in the reverse direction, with $dH_m\ge m$ for **every** $m\ge d$. The proof leaves open which case holds. Finite rows alone do not settle the limit.

## Why the comparison tolerates rounding

Write $E_N$ for the total periodic ground energy. For $|\alpha-\beta|\sqrt N\le1/8$, [comparing the charges](ProbeCharge.lean) gives

$$
\alpha\sqrt{2E_N(\beta)}
\le\beta\sqrt{2E_N(\alpha)}+|\alpha-\beta|\sqrt N.
$$

The analogous inequality for the limiting density follows on dividing by $\sqrt N$ and taking the limit. At a zero, the [surface bound](../surface/README.md) gives $E_N(\alpha)\le\alpha^2$. Thus $E_N(\beta)\le1/2$ in the window. Conversely, if the prescribed coefficient passes at $\beta$, then $Ne(\beta)<13$. Using the limiting inequality in the other direction gives [$Ne(\alpha)<18$](ProbeEnergy.lean).

For the first implication one still needs to show that total energy at most $1/2$ forces a pass. For $N\ge5$ the [normalized path sum](ProbeAllowance.lean) is at least $4^{-N}$. Indeed the spectral factor $\rho=1-2E_N(\beta)/N$ has $\rho^N\ge\exp(-5/4)\ge1/4$. The decomposition by extra moves has $N^2+1\le2^N$ pieces, so one has weight at least $8^{-N}$. This is the exact input required by the [copy and rounding argument](ProbePass.lean). For $N=3,4$ the elementary comparison for at most $27N$ marks suffices.

## Why the lengths converge

Put a half-open cell $(\beta_i-1/(48m),\beta_i+1/(48m)]$ around each passing sample. These cells are [pairwise disjoint](ProbeCells.lean). Their union contains every zero in the window. A point of positive density in the window eventually lies outside the union because $1/(2m^2)$ tends to zero. Each point outside the window also eventually lies outside. The indicators [converge pointwise](ProbeCover.lean), with support in $[0,1]$, proving the first measure limit.

The last passing sample lies strictly above the [lower bound on the first zero](../frontier/README.md) for the same ring. Its left cell boundary lies strictly below $p$ because the cell of $p$ passes. These two inequalities give the [limit for $J_m$](ProbeExtent.lean). Subtraction yields the measure of all returns to positive density, including cases with several disjoint intervals.

## Verification

The Lean namespace is `Theory.KitaevPauli.Ring.Probe`. The audit checks [84 theorems](ProbeAudit.lean). The independent kernel replay covers 821 declarations across 64 modules including 50 prerequisites. No numerical walk data enter this proof.

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/probe/check.py
~~~
