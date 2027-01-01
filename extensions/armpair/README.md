# Two positive sections of a longer chain

[Coordinates](ArmPairSlice.lean) · [Block equations](ArmPairAction.lean) · [Square](ArmPairCouple.lean) · [Bounds](ArmPairCone.lean) · [Mass](ArmPairMass.lean) · [Tests](ArmPairTest.lean) · [Matrix certificate](ArmPairWitness.lean) · [Replay](records/replay.log)

Let $C=C_n(t)$ be the [one-pin charge](../splice/README.md) on $n$ free bits and $G=\partial_t C$. Use $0.098<t<0.174$. All vector inequalities in this note hold coordinate by coordinate.

For **any fixed real** $K$ and $B\ge 0$, define

$$
\mathcal C_K=\{x>0:\ Cx\ge0,\ C^2x>Kx\}.
$$

It suffices to prove, at arbitrarily large sizes and every parameter in the interval,

$$
u^\top Gv\ \ge\ -B\,u^\top Cv \qquad (u,v\in\mathcal C_K).
$$

The [earlier mixed test](../conetest/README.md) requires a positive pairing on a larger cone, and its certificate compares two independently chosen couplings. Here both vectors use a single coupling. The charge can have an arbitrarily large fixed coefficient on the right. The new condition on the square holds at every coordinate separately. Lean proves the implication for the bulk. The mixed inequality at unbounded sizes remains open.

## Why the square enters

Split a positive unit ground vector $w$ for the longer chain into its even and odd sections $u,v$. In each section the first $n$ bits index the entries and the last bit completes the prescribed parity. With $P$ denoting parity on those first bits, $g=1+t$ and $C_{n+1}(t)w=sw$, the [exact equations](ArmPairCouple.lean) are

$$
Cu=(s+g+P)v,\qquad Cv=(s-g+P)u.
$$

Write $\{C,P\}=2F$. The [diagonal entries](ArmPairParity.lean) of $F$ are either $t$ or $2+t$. Applying $C$ again gives

$$
C^2u=(s^2-(g-P)^2)u+2Fv,\qquad
C^2v=(s^2-(g+P)^2)v+2Fu.
$$

When $s>2+t$ and $s^2-(2+t)^2\ge K$, both vectors belong to $\mathcal C_K$. Moreover

$$
s(\|u\|^2-\|v\|^2)>t,\qquad
w^\top G_{n+1}w=\|u\|^2-\|v\|^2+2u^\top Gv.
$$

Indeed $(s+t)\|v\|^2<u^\top Cv\le (s-t)\|u\|^2$ by the two equations and symmetry. The strict inequality uses the even vacuum entry. A return to positive bulk density forces [arbitrarily steep descent at large $s$](../armdrop/README.md), violating the proposed mixed bound on these particular sections for every sufficiently large $n$.

## A test with exact zeros

The [affine crossing argument](../armbarrier/README.md) also permits the choice $s=2+t$. The odd coordinates of $Cv$ then vanish. In this case it suffices to show

$$
  (2+2t)u^\top Gv \ge u^\top Cv
$$

for $u,v\in\mathcal C_0$ with this additional vanishing condition. A falling crossing would give $w^\top G_{n+1}w\le1$, hence $u^\top Gv\le\|v\|^2$, contradicting the strict inequality above.

## Matrix version

For the first test choose two matrices $X,Y$ with $2^n$ columns and the same arbitrary number of rows. Each must have the form

$$
  M_0+M_1 C+M_2(C^2-KI)
$$

with its own three entrywise nonnegative matrices. The inequality $X^\top Y\le G+BC$ entrywise implies the desired bound since $Xu$ and $Yv$ are nonnegative. Matrices may depend on the size and parameter.

## Reproduction

With the base library and the dependencies through [Interval98](../interval98/README.md) built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/armpair/check.py
~~~

The checker audits 42 statements and replays 119 declarations across eight new modules.
