# A test in half the dimension

[Transition theorem](HalfSiteTest.lean) · [Linear inequalities](HalfSiteLinear.lean) · [Eigenspaces](HalfSitePair.lean) · [Check](check.py) · [Kernel replay](records/replay.log)

For the [directed field problem](../tiltfield/README.md) one may retain only configurations with the chosen bit empty. The reduction is exact for every positive $t$ and every real spectral parameter. At a cut root a return of positive bulk density would force **two distinct eigenvalues with strictly positive eigenvectors**, one zero and one negative. Lean proves this implication at every sufficiently large size. The exclusion at unbounded sizes remains open.

## The smaller matrix

Use $n+1$ free bits and write $D=D_{n+1}(t)$. Set $L$ to the [creation part](../tiltfield/TiltFieldDirection.lean) of $\gamma_i$, with $0\le i<n+1$. Let $R$ [select](HalfSiteSelect.lean) the $2^n$ coordinates with bit $i$ empty, and write $J=LR^{\mathsf T}$. Then [the projection identities](HalfSiteProject.lean) give

$$
 RR^{\mathsf T}=J^{\mathsf T}J=I,\qquad JR=L.
$$

Form $M=DL+LD$, which is [invertible](../tiltfield/TiltFieldInverse.lean), and put

$$
 Q=M^{-1}D,\qquad K=R D Q R^{\mathsf T},\qquad V=QJ .
$$

The [algebra](HalfSiteAlgebra.lean) uses $L^2=0$ to get $QL+LQ=I$ and $DQL=LDQ$. The [reconstruction](HalfSiteLift.lean) obeys $RV=I$, $LV=J$ and $DV=JK$. Thus

$$
 Dv=s L v \quad\longleftrightarrow\quad Kq=s q,\qquad q=Rv,\quad v=Vq .
$$

[Lean proves both directions](HalfSitePair.lean). At every nonpositive real eigenvalue, [the eigenspace](HalfSiteRay.lean) is one-dimensional and contains a strictly positive vector. The argument uses a positive eigenvector of the squared charge. It makes no assumption of symmetry of $K$ or of algebraic simplicity.

## A linear test

Take $0<i<n+1$ and a determinant root $t$ strictly between the smallest and largest positive roots. Let $u$ be a positive unit kernel vector of $D$ and put

$$
 x=Ru,\qquad y=J^{\mathsf T}u .
$$

Then $x>0$, $Kx=0$ and [the left equation](HalfSiteLeft.lean) gives $K^{\mathsf T}y=0$. If the bulk density becomes positive again, then at **every sufficiently large size** some such root and site satisfy $y^{\mathsf T}x<0$. There must also be $q>0$ and $s<0$ with $Kq=sq$, $Vq>0$ and $y^{\mathsf T}q=0$.

It suffices to find, at each candidate root and site along any unbounded sequence of sizes, a vector $c$ satisfying the entrywise inequalities

$$
 c\ge 0,\qquad y+K^{\mathsf T}c>0 .
$$

Indeed the dot product of the second vector with $q$ would be $s\,c^{\mathsf T}q\le0$. The [linear criterion](HalfSiteLinear.lean) formalizes the contradiction. It leaves the construction of $c$ as a separate problem.

## Reproduction

With the base library built, run at the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/halfsite/check.py
~~~

The checker rebuilds the dependencies, [audits](HalfSiteAudit.lean) all 37 theorems and replays all 73 declarations in the nine new modules.
