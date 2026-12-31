# An increasing sequence of interior roots

[Root selection](TurnRoots.lean) · [Equivalence](TurnEnd.lean) · [Kernel vectors](TurnSign.lean) · [Overlap identities](TurnPair.lean) · [Main tests](TurnTest.lean) · [Replay record](records/replay.log)

Both extreme positive roots of the cut determinant decrease strictly with length. If the ground-energy density becomes positive again above its first zero, there must also be **an increasing sequence of interior roots, one at every sufficiently large length**. At these roots the direction of the charge has a nonpositive expectation. The corresponding vectors at neighboring sizes obey bounds on three overlaps. These consequences are proved in Lean. Excluding the increasing sequence for the Kitaev chain remains open.

## Which roots to follow

Let $p$ be the first zero of the periodic energy density $e(\alpha)$ and set $t=1/\alpha-2$. Work with $f(t)=e(1/(2+t))$ for $t\ge0$. The [signed cut charge](../../Kitaev/Cut/Cube.lean) $D_n(t)$ acts on $n$ free bits. Put $N=n+1$. We use

$$
D_0(t)=(t-1)I,\qquad
D_{n+1}(t)=
\begin{pmatrix}
 D_n(t)&tI\\
 tI&-D_n(t)-2T_n
\end{pmatrix}.
$$

Here $T_n$ flips the first bit, and $J_n$ flips the first two bits, or all available bits for $n<2$. We set $T_0=J_0=I$. Denote the [direction](../localize/CutDirection.lean) of the affine family by $\Gamma_n$. It is symmetric and satisfies $\Gamma_n^2=NI$.

Let $a_n,b_n$ denote the [smallest and largest positive roots](../roots/README.md) of $\det D_n(t)$, and $a,b$ their respective limits. Then $a\le b$, $p=1/(2+b)$, and $f(b)=0$. The signed ground value $s_n(t)$ is the eigenvalue of $D_n(t)$ on the positive ground line of $D_n(t)^2$. At any fixed $t>0$ it [increases strictly with size](../../Kitaev/Cut/Length.lean). At $b>0$ it is negative at every size.

If $a<b$, take $n$ so large that $a_n<b$. The [selected root](TurnRoots.lean) $t_n$ is the largest positive root at or below $b$. It lies strictly below $b$, with $s_n(t)<0$ throughout $(t_n,b]$. Since $s_{n+1}(t_n)>0$, the next selected root is strictly greater than $t_n$. Discarding the first size ensures $a_n<t_n<b_n$.

[TurnChain](TurnChain.lean) and [TurnEnd](TurnEnd.lean) prove that the existence of this sequence is equivalent to failure of the single transition. Its limit $r\in(a,b]$ is a zero of $f$ approached from the left by points of positive density, and $f$ vanishes on $[r,b]$.

## The sign at each selected root

Fix a positive unit vector $w$ in the kernel at $t_n$, and a positive unit ground vector $v$ at $y\in(t_n,b]$. Symmetry gives

$$
(y-t_n)\langle w,\Gamma_n v\rangle=s_n(y)\langle w,v\rangle<0.
$$

By [compactness of the ground vectors](TurnSign.lean), one can choose a limiting unit vector $u_n$ in the kernel as $y$ approaches $t_n$ from the right. The resulting inequality holds for every $w$ at $t_n$, in particular

$$
\langle u_n,\Gamma_n u_n\rangle\le0.
$$

No simplicity of the determinant root is assumed. Thus it suffices to show strict positivity at all interior roots for arbitrarily large $n$ by [single_of_root_direction](TurnTest.lean).

## Three positive overlaps

Write $t=t_n$, $y=t_{n+1}$, $\delta=y-t>0$, $u=u_n$ and $u_{n+1}=(v,w)$, splitting on the new bit. Define

$$
B=\langle u,w\rangle,\quad C=\langle u,T_n v\rangle,\quad
F=\langle u,J_n w\rangle,\quad L_n=B+C+F.
$$

Each overlap is positive since the vectors are positive and $T_n,J_n$ are permutations. The [two block equations](TurnPair.lean) are $D_n(y)v=-yw$ and $(D_n(y)+2T_n)w=yv$. Pairing the first with $u$ and the second with $T_n u$, and using $\{T_n,D_n(y)\}=2(yI-J_n)$, gives

$$
\delta\langle\Gamma_n u,v\rangle=-yB,\qquad
yC+2F+\delta\langle\Gamma_n u,T_n w\rangle=2(1+y)B .
$$

By [Cauchy–Schwarz](TurnSize.lean) each direction pairing has magnitude at most $\sqrt N$. Since $0<y\le1$, this [implies](TurnBoundary.lean)

$$
y^2 L_n \le 6\delta\sqrt N.
$$

The roots are increasing and bounded away from zero along this sequence. Both [series](TurnVariation.lean) therefore converge, starting at any size $n_0$ in the sequence.

$$
\sum_{n\ge n_0}\frac{t_{n+1}-t_n}{t_{n+1}} <\infty,\qquad
\sum_{n\ge n_0}\frac{L_n}{\sqrt{n+1}}<\infty.
$$

## Consequence for a set of sizes

Fix any $K>0$. Outside a set of sizes with $\sum 1/(n+1)<\infty$, all three [strict inequalities](TurnRare.lean) must hold simultaneously.

$$
K N (y-t)< y,\qquad
K N B<-\langle\Gamma_n u,v\rangle,\qquad K\sqrt N L_n<1 .
$$

Indeed, if the sum of the two series terms multiplied by $K$ is less than $1/N$, the first and third inequalities follow. The first identity for the overlaps then proves the second. The exceptional indices have finite harmonic sum by comparison with the two series.

The [finite tests](TurnBounds.lean) allow an arbitrary fixed constant $K$. Either of the following bounds would suffice for all sufficiently large $n$, considering any positive roots $t<y$ at lengths $n$ and $n+1$ and their positive unit kernel vectors.

* $-\langle\Gamma_n u,v\rangle\le K N B$.
* $1\le K\sqrt N L_n$.

More generally, [single_of_large_set](TurnTest.lean) allows any set of sizes of divergent harmonic sum. It suffices to exclude simultaneous occurrence of the inequalities and both nonpositive direction expectations, just for roots in the interiors of the respective root ranges.

## Verification

The [audit](TurnAudit.lean) covers all 58 theorems in `Theory.KitaevCut.Turn`. The [kernel replay](records/replay.log) checks 109 declarations in 12 modules, including the dependency on the direction of the cut charge. No numerical hypothesis is used in the proofs of the implications.

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/turn/check.py
~~~
