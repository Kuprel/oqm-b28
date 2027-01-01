# A stronger row test by retaining squares

[Quadratic identity](ConeSquareGram.lean) · [Single pivot](ConeSquareRows.lean) · [Failure test](ConeSquareReject.lean) · [Example](ConeSquareExample.lean) · [Physical comparison](ConeSquareBound.lean) · [Kernel replay](records/replay.log)

The [original coefficient test](../coneweights/README.md) discards positive off-diagonal entries of a symmetric matrix. Some of those entries are useful for proving a whole square nonnegative. This version keeps any finite number of squares before applying the weighted row bound.

## Certificate

Fix a coefficient $C$ of the inverse-charge numerator and write $r_i$ for the number of configurations in class $i$. Form the symmetric matrix $S_{ij}=r_i C_{ij}+r_j C_{ji}$. Choose $b>0$ and real vectors $f_l$. Set

$$
 M=bS-\sum_l f_l f_l^\top.
$$

Write $Z$ for $M$ with positive off-diagonal entries set to zero. A positive vector $w$ with $Zw\ge0$ proves $v^\top M v\ge0$ for every $v\ge0$. Adding back $\sum_l(f_l^\top v)^2$ gives the required inequality $v^\top S v\ge0$. [Lean proves](ConeSquareGram.lean) this with arbitrary scales and ranks. Taking no squares recovers the [previous test](ConeSquareRows.lean).

A convenient choice uses one index $p$ with $S_{pp}>0$. Take $b=S_{pp}$, $f_p=b$ and $f_i=\min(S_{ip},0)$ for $i\ne p$. The new pivot row has no negative entries, and all the arithmetic stays integral for integral input.

There is also an obstruction to the previous row test for a fixed coefficient. Let $Z_0$ be $S$ with its positive off-diagonal entries removed. A nonnegative vector $v$ with $v^\top Z_0 v<0$ rules out **every** positive scaling for that test. The [proof](ConeSquareReject.lean) allows every symmetric comparison matrix permitted by the previous definition. A [three-dimensional example](ConeSquareExample.lean) separates the two tests even for a rank-one Gram matrix.

## Consequences and limitations

The [polynomial argument](ConeSquareForm.lean) and [ring comparison](ConeSquareBound.lean) give $\alpha^2 E_N(\beta)\le\beta^2 E_N(\alpha)$ for $0<\alpha<\beta<1/2$ when all coefficients pass. The same file states the conditional implication at unbounded sizes. The test controls every nonnegative vector of class amplitudes. The energy comparison itself only uses a ground vector. [Lean rules out the test](../conelimit/README.md) on all rings with at least $10^{65}$ sites. The one-transition question remains open.

## A separation on a physical ring

The [15-site integer check](large.log) uses 1,096 rotation classes. In this calculation the original row test has a genuine obstruction at degree one. The checker exhibits a negative quadratic form on a nonnegative vector after discarding positive off-diagonal entries. By [the rejection theorem](ConeSquareReject.lean), changing the positive weights alone cannot fix that coefficient.

Retaining one square at pivot 49 works at each of degrees one through four. All the other coefficients pass without a square. The run took about five hours on one CPU. The computation uses GMP outside Lean.

## Reproduction

From the B28 directory with the pinned Lean toolchain,

```sh
nice -n 10 lake build Kitaev.Modulus Kitaev.GroundMomentum
nice -n 10 lake env python3 -B extensions/conesquare/check.py
```

This audits [23 statements](ConeSquareAudit.lean) and replays 47 declarations across six modules.

From this directory with GMP development headers,

```sh
nice -n 10 c++ -O3 -std=c++17 square.cpp -lgmp -o square
nice -n 10 ./square 3 4 5 6 7 8 9 10 11 12 13 > result.log
cmp result.log small.log
nice -n 10 ./square 15 > result15.log
cmp result15.log large.log
```

The [exact program](square.cpp) checks the [row and coefficient recurrence](../coneweights/README.md) and the weighted comparisons. In this [regression run](small.log) it exercises pivot 49, indexed from zero, on the degree-one coefficients for 11, 12 and 13 sites. The count `pairs_examined` includes negative off-diagonal pairs in every attempted comparison, including the initial tests before the pivot. These are external integer calculations. The Lean replay verifies the mathematical rules separately.
