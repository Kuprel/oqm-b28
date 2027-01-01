# A coefficient test with independent site weights

[Products](AxesProduct.lean) · [Rescaling](AxesScale.lean) · [Physical path](AxesPath.lean) · [Cut determinants and the zero set](AxesTest.lean) · [Kernel replay](records/replay.log)

Let $D_n(t)$ be the [signed charge](../../Kitaev/Cut/Cube.lean) on $n$ free bits, where $t=1/\alpha-2$. The new test uses two orders on polynomial terms. It allows the fields at different sites to have different positive weights.

**Lean proves the implication.** If arbitrarily large $n$ have a certificate, the zero set in $[0,1/2]$ is an interval. Whether certificates exist at unbounded sizes remains open. This directory does not assume that they do.

## The finite test

Choose a finite set $S$ of nonnegative integer exponent vectors and two arrays $A_u,B_u\ge0$ on $S$. Write $A(X)=\sum_{u\in S}A_u X^u$, and likewise for $B$. The certificate at size $n$ requires the identity

$$
\det D_n(t)=A(X(t))-B(X(t)),\qquad t>0,
$$

with $X_i(t)=t^2$ on a chosen subset $E$ and $X_i(t)=t(t+2)$ elsewhere. In the site interpretation $E$ contains the two ends. The certificate allows collecting variables of the same type.

Use two degree functions on $S$,

$$
d_0(u)=\sum_i u_i,\qquad d_1(u)=d_0(u)+\sum_{i\in E}u_i.
$$

For **each** degree function $d$, let $A_r$ and $B_r$ collect the terms of degree $r$ using the original multivariate monomials. Check the following with a cutoff $m$ that may depend on $d$.

1. $B_r$ has a positive coefficient for every $0\le r\le m$ and vanishes for $r>m$.
2. Some $A_j$ has a positive coefficient with $j>m$.
3. Every coefficient of $B_r A_{r+1}-A_r B_{r+1}$ is nonnegative for $0\le r<m$.

For instance the coefficient to check at $w$ is

$$
\sum_{\substack{u+v=w\\d(u)=r,\ d(v)=r+1}}
(B_u A_v-A_u B_v).
$$

[AxesProduct](AxesProduct.lean) proves this expansion by collecting the terms of a finite double sum. The real coefficient arrays in Lean also cover integer arrays. In particular one may take the positive and negative parts of a signed array. Exact verification of the determinant identity is a separate requirement.

## Why two orders suffice

At any fixed positive $X$ the quotients $A_r(X)/B_r(X)$ are nondecreasing through $m$. Thus $B_i A_j-A_i B_j\ge0$ whenever $i<j$, including the cases where one or both denominators vanish. The inequality is strict for $i=0$ and the witness $j>m$ from step 2. For $z>1$,

$$
B(X)\sum_j z^j A_j(X)-A(X)\sum_j z^j B_j(X)
=\sum_{i<j}(z^j-z^i)(B_i A_j-A_i B_j)>0.
$$

The [order lemma](AxesOrder.lean) uses the symmetric double sum and avoids division by layer coefficients. By [homogeneity](AxesLayers.lean), the ratio $A/B$ increases strictly when all variables are multiplied by $z$, and also when the variables in $E$ are multiplied by $z^2$ while the other variables are multiplied by $z$.

For $0<a<b$ apply the first rescaling with $z=((b+2)/(a+2))^2$, then the second with $z=b(a+2)/(a(b+2))$. Both factors exceed one. They carry $X(a)$ to $X(b)$ even if each coordinate is first multiplied by an arbitrary fixed positive weight. The proof gives strict increase of $A/B$ on every such path. In particular $A-B$ is strictly positive after any positive zero.

The cut determinant has a [first positive root](../../Kitaev/Cut/Roots.lean) at every size. A certificate gives uniqueness there. The [third-root theorem](../../Kitaev/Cut/Transitions.lean) rules out a gap in the thermodynamic zero set if this happens at arbitrarily large sizes.

## Reproduce the proof

From the B28 directory with the pinned Lean toolchain,

```sh
lake build Kitaev.Cut.Transitions
lake env python3 -B extensions/axes/check.py
```

The [checker](check.py) compiles the six modules, audits 24 theorems and replays 80 declarations. It stops on any warning or unexpected axiom.
