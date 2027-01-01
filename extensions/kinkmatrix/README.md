# Certifying a family of quadratic inequalities in Lean

[Matrix test](KinkMatrixDiag.lean) · [Cubic interpolation](KinkMatrixInterpolate.lean) · [Window operators](KinkMatrixLayout.lean) · [Audit](KinkMatrixAudit.lean) · [Replay](records/replay.log)

The [four-bit argument](../kinkwindow/README.md) bounds the adjacent contribution to the derivative using three inequalities on a continuous parameter interval. This library proves the validity of the matrix checks used in that argument. The library is independent of the numerical choices of potential and multipliers.

## Strict positivity

Represent the row and column indices by binary strings. For each square integer matrix $H$ and candidate integer matrix $E$, set $R=H-E^\top E$. The Boolean test `strict` requires $R=R^\top$ and, in each row $i$,

$$
\sum_j |R_{ij}|<2R_{ii}.
$$

Indeed, applying $2|x_i x_j|\le x_i^2+x_j^2$ to the off-diagonal terms gives

$$
x^\top Hx\ge x^\top Rx\ge \sum_i (2R_{ii}-\sum_j|R_{ij}|)x_i^2.
$$

This is strictly positive if at least one coordinate is positive, as required for windows. The [integer algebra](KinkMatrixAlgebra.lean) also proves that an entrywise nonnegative matrix has nonnegative quadratic form on vectors with nonnegative entries.

## Interpolation

With the notation of the [integer check](../kinkwindow/README.md#exact-matrix-verification), the expression of interest is

$$
LS^2T+kP^\top qP-8R^\top qR-8X^\top NX.
$$

Here $R$ denotes a window map, unrelated to the remainder in the strict positivity test. At weights $s,t\ge0$ with $s+t=1$, each of $P,R,X,q,N$ is an affine combination of its two endpoint values. The [four coefficient matrices](KinkMatrixData.lean) are obtained by collecting the terms multiplying $s^3,s^2t,st^2,t^3$. The constant term is included by multiplying it by $(s+t)^3$. The theorem `benefit` proves positivity after removing the last subtraction, given four positive coefficient forms, nonnegative endpoint multipliers and nonnegative coordinates of $Xx$.

The integer [charge](KinkMatrixCharge.lean) and [reflection](KinkMatrixReflect.lean) recursions implement $4000D_n(p/1000)$ and $2^{n/2}W_n$. The theorem [node_nn](KinkMatrixVisible.lean) proves the needed coordinate signs from the window conditions. It allows both the physical parameter and the map producing the auxiliary vector to vary along the segment.

## Reproduction

From a checkout with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/kinkmatrix/check.py
~~~

The checker audits 52 statements and replays 212 declarations across 11 modules.
