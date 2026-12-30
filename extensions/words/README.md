# A test with two integer matrices

At each length take two fixed integer matrices $A,B$, a symmetric integer matrix $G$ and the vacuum vector $\delta$. The following condition at arbitrarily large lengths implies that the bulk zero set is an interval.

> For any two words $U,V$ in $A,B$, including the empty word,
> $$ (U\delta)^\top G(V\delta)\ge0. $$

[ProductClosure](ProductClosure.lean) gives a way to check **all word lengths at once**. Find a finite family of integer vectors $r_i$ with the following properties.

1. The nonnegative rational cone spanned by the family contains $\delta$.
2. Both $Ar_i$ and $Br_i$ belong to the cone for every $i$.
3. Every $r_i^\top G r_j$ is nonnegative.

A positive integer denominator may be chosen separately for each representation. Iterating the two matrices stays in the cone, so the pairing condition holds by bilinearity. [ProductExamples](ProductExamples.lean) verifies such families in Lean for one and two free bits. **Finding families at unbounded sizes is open.** There is also a weaker test that averages over words with the same letter counts.

## Matrices and physical consequence

Use $t=1/\alpha-2$, $n$ free bits, and $N=n+1$ sites. The two-pin charge and the flip start at $D_0(t)=[t-1]$, $T_0=[1]$ and obey

$$
D_{n+1}(t)=\begin{pmatrix}D_n(t)&tI\\ tI&-D_n(t)-2T_n\end{pmatrix},
\qquad T_{n+1}=\begin{pmatrix}0&I\\ I&0\end{pmatrix}.
$$

Write $\Gamma=D_n(1)-D_n(0)$, so $D_n(t)=D_n(0)+t\Gamma$ and $\Gamma^2=NI$. Set

$$
M(t)=\big[4n+1+(4n+2)t+Nt^2\big]I-D_n(t)^2,
\qquad A=M(0),\quad B=M(1)-M(0),\quad G=\Gamma-D_n(0)-2I.
$$

The quadratic terms cancel. [ProductMatrices](ProductMatrices.lean) proves $M(t)=A+tB$ and [ProductBlocks](ProductBlocks.lean) proves that $A,B$ have nonnegative entries. The comparison matrix $G$ has signs of both kinds.

Take $0<a<b$ and let $u,v$ be the positive unit ground vectors of $D_n(a)^2,D_n(b)^2$. They are eigenvectors of the respective signed charges, with eigenvalues $s_a,s_b$. The [mixed pairing identity](ProductPair.lean) is

$$
(b-a)u^\top Gv = \big[(s_b+2)(1+a)-(s_a+2)(1+b)\big]u^\top v .
$$

Suppose $(M(a)^m\delta)^\top G(M(b)^k\delta)\ge0$ for all $m,k\ge0$. Then $u^\top Gv\ge0$. In particular $(s_a+2)/(1+a)\le(s_b+2)/(1+b)$. Since $s_a\ge a-1$, this gives the [unit secant bound](ProductSecant.lean)

$$
s_b-s_a\ \ge\ b-a .
$$

At a positive determinant root the signed ground value is zero, so the inequality precludes two distinct positive roots. By the [transition theorem](../../Kitaev/Cut/Transitions.lean), this at arbitrarily large lengths implies $e(\alpha)=0$ throughout $[p,1/2]$, where $p$ is the first zero of the limiting periodic energy density.

### Passing from powers to the ground vector

[ProductCone](ProductCone.lean) uses a variational proof. Let $H=D^2-s^2I$ be positive semidefinite with a simple kernel spanned by the unit vector $u$. Suppose a closed convex cone contains a vector with positive overlap with $u$ and is invariant under $dI-H$. Maximize the overlap over its unit vectors and call a maximizer $v$. For every sufficiently large $x$, the vector $xv-Hv$ is in the cone. Its overlap with $u$ is $x$ times the maximum. Hence

$$
x^2\le \|xv-Hv\|^2=x^2-2x v^\top Hv+\|Hv\|^2.
$$

This implies $v^\top Hv=0$, so $v=u$. [ProductOrbit](ProductOrbit.lean) applies this argument to intersections of closed half spaces, first for one column and then for the other. It needs no estimate of the spectral gap.

## A weaker integer test

For $0\le i\le m$, let $c_{m,i}$ be the sum of $U\delta$ over all length-$m$ words with $i$ copies of $B$. With $c_{0,0}=\delta$ and zero outside the indicated range, the [recursion](ProductGrid.lean) is

$$
c_{m+1,i}=A c_{m,i}+B c_{m,i-1}.
$$

It suffices that all integers $c_{m,i}^\top G c_{k,j}$ be nonnegative, since these are exactly the coefficients of the mixed pairing of powers in the two variables. [ProductWords](ProductWords.lean) proves the implication from words to coefficients. [ProductEdges](ProductEdges.lean) proves that both faces $i=0$ and $j=0$ are nonnegative at every length and depth. By symmetry only $1\le i\le j$ needs to be checked. If a second transition exists, [eventual_witness](ProductCoefficients.lean) forces a negative entry at every sufficiently large length.

## Verification

Run the following with the project's Lean toolchain and mathlib on the search path, from the repository root.

~~~sh
python3 -B extensions/words/check.py
~~~

The [kernel replay](records/replay.log) checked 173 declaration types across 14 modules, with no skipped entries. The [axiom list](records/axioms.txt) covers 68 statements, including the concrete certificates. The proof of the single transition is conditional on a sign test or a family of certificates at unbounded lengths.

### Finite calculations

The [integer program](integers.py) uses Python integers for the recursive charge and python-flint for exact matrix multiplication. The [record](records/integers.log) covers $1\le n\le 14$ ($2$ through $15$ sites). At each size it checks all $231^2$ ordered entries with both depths at most 20 in the coefficient test, and all $256^2$ pairs of words of length 8. This is 1,664,558 nonnegative entries in total. The length-8 test also covers shorter words because $A\delta=4n\delta$ for $n\ge1$, so extra copies of $A$ can be applied to the vacuum first. These finite calculations are independent of the Lean proofs and give no bound on the first possible failure beyond the tested range.

~~~sh
nice -n 10 python3 -B extensions/words/integers.py --last 14 > /tmp/b28-words.log
diff -u extensions/words/records/integers.log /tmp/b28-words.log
~~~
