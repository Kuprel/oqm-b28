# A common interval of failing fractions

[Shared interval](FractionShared.lean) · [Grid criterion](FractionGrid.lean) · [Arbitrary denominators](FractionCells.lean) · [Independent replay](records/replay.log)

Consider the [two walks](../drift/README.md) of length $k$ on $n$ free bits, one starting empty and one starting at a singleton. Let $Z_i$ count pairs with $i$ marks, summed over the choice of singleton. Let $A_i$ and $B_i$ count choices of one distinguished forward mark on the singleton and empty sides, respectively. At allowance $d$ the index fails if

$$
 B_i>A_i+d Z_i.
$$

## Same fractions at every large cut

If the energy density becomes positive after the first zero, there must be a common center $q$ with $98/1049<q<7973/50000$. Fix any neighborhood of $q$ and any integer $d\ge0$. There is a nonempty open interval of mark fractions on which the following obstruction holds.

* For every sufficiently large cut $n$, every fixed rational $i/(2N)$ in that interval lies in the prescribed neighborhood and fails at lengths $Nj$ and mark counts $ij$ for all sufficiently large $j$.
* The interval and cut threshold are chosen before the denominator or fraction. The threshold for $j$ can depend on the cut and the fraction.
* For every sufficiently large $N$ the interval contains at least $N/B$ consecutive grid indices for a common $B>0$. [Theorem obstruction](FractionGrid.lean) gives this with integer comparisons.

[Theorem shared](FractionShared.lean) also applies at each fixed real fraction $f$ by taking all indices within distance less than one of $2kf$. The [earlier gap theorem](../bandlocal/README.md) has a different strength. It covers every length and allows a logarithmic allowance, with an interval that can depend on $n$.

## Sufficient tests for one transition

Fix a single $d$. At a cut $n$, count a rational $i/(2N)$ as passing if $B_{ij}\le A_{ij}+dZ_{ij}$ at lengths $Nj$ for arbitrarily large $j$. Either of these would suffice.

1. [Diagonal test](FractionGrid.lean). At arbitrarily large $n$, take $N=n$. For each $i$ with $98(2N)<1049i$ and $50000i<7973(2N)$, the fraction passes.
2. [Dense test](FractionCells.lean). For every lower bound $M$ on cut size, take arbitrarily fine grids of mesh $1/(2N)$. Each closed cell strictly inside $(98/1049,7973/50000)$ contains a passing fraction for some $n\ge M$. The cut and the denominator may both depend on the cell.

[The localized version](FractionGrid.lean) allows a different constant allowance in each neighborhood. Establishing any of these hypotheses at unbounded sizes remains open.

## How to keep an interval fixed

Write $\lambda_n(t)$ for the leading eigenvalue of the walk and $a_n(t)=t\lambda_n'(t)/\lambda_n(t)$ for the mean fraction. The [pin estimate](FractionRate.lean) gives a limiting function $P(t)=\lim_n\lambda_n(t)/(n+1)$ with

$$
 4+4t\le P(t)\le(2+t)^2 .
$$

[Convexity](FractionSecant.lean) comes from the Rayleigh principle. Comparing secants at $x/2,x,y,2$ gives $P(x)<P(y)$ and $xP(y)<yP(x)$ whenever $0<x<y<1$. For $\Delta=(P(y)-P(x))/(y-x)$ the [slope bounds](FractionSpread.lean) then yield

$$
 \limsup_n a_n(x)\le \frac{x\Delta}{P(x)}
 <\frac{y\Delta}{P(y)}\le\liminf_n a_n(y).
$$

An interval strictly inside this gap is in every sufficiently large image $a_n([x,y])$. The [large-excess estimate](FractionForce.lean) supplies $[x,y]$ close to the chosen zero. The [signed local limit](../bandlocal/BandFailure.lean) gives the sign at each mean. The [scaling argument](FractionRational.lean) takes rational fractions along exact multiples, with no rounding.

## Verification

The [audit](FractionAudit.lean) covers 32 theorem statements. Independent replay checked 1669 declarations across 191 modules. Use the [synthesis guide](../synthesis/README.md) through the zero interval at $0.098$ with the pinned Lean version. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/fixedfraction/check.py
~~~

The checker accepts `--lake` to locate prerequisite outputs elsewhere.
