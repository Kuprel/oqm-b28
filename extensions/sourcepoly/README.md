# Detecting all roots with one polynomial column

[Source lemma](SourcePolySource.lean) · [Recurrence](SourcePolyColumn.lean) · [Ratios](SourcePolyRatio.lean) · [Two sources](SourcePolyCross.lean) · [Single-transition criterion](SourcePolyTest.lean) · [Kernel replay](records/replay.log)

Write $D(t)=D(0)+tG$ for the [signed cut charge](../../Kitaev/Cut/Cube.lean) with $n$ free bits. One polynomial vector $V(t)$ and one scalar polynomial $P(t)$ suffice to detect **every positive root** of $\det D(t)$. The checker never needs to identify $P$ as a determinant. The recurrence only involves matrix-vector products.

## One column

Use any nonzero vector $f$ with nonnegative components, for example the empty configuration $\delta$. For $m>0$ write

$$
 V(t)=\sum_{j<m} V_j t^j,\qquad P(t)=\sum_{j=0}^{m}P_jt^j .
$$

Set $V_m=0$. Check $D(0)V_0=P_0 f$ and

$$
 D(0) V_{j+1}+G V_j=P_{j+1}f\quad (0\le j<m).
$$

These equations say $D(t)V(t)=P(t)f$. At a positive root of the determinant, the [sign rule](../../Kitaev/Cut/Positive.lean) for the connected square gives a strictly positive vector $u$ with $D(t)u=0$. Pairing with $u$ gives $0=P(t)u^\top f$, so $P(t)=0$. If $V(t)\ne0$, the converse holds as well.

Choose $S_0,\ldots,S_{m-1}>0$ and $S_m=0$. The entries of the vectors $V_j$ can have either sign. Require $P_m>0$ and

$$
 P_{j+1}S_j\ge P_j S_{j+1}\qquad(0\le j<m).
$$

The [ratio theorem](SourcePolyRatio.lean) shows that $P(t)/\sum_j S_jt^j$ is strictly increasing on $t>0$. The leading term enforces strictness even when some other comparisons are ties. Thus there is at most one positive root of the determinant. Existence follows from the [first-root theorem](../../Kitaev/Cut/Roots.lean).

One useful choice is $S_j=\sum_x V_j(x)$. The denominator is then positive at positive $t$, which excludes a zero vector and gives the exact root equivalence.

## A second test

One can take a second, independently chosen column $W$ with source $g\ge0$ nonzero and polynomial $Q$, obeying the same recurrence at a possibly different length. It suffices to have $V_i^\top G W_j\ge0$ for every pair and strict positivity for one pair. Indeed, if $a,b>0$ are determinant roots, then $D(a)V(a)=D(b)W(b)=0$. Thus

$$
 0=V(a)^\top (D(a)-D(b))W(b)=(a-b)V(a)^\top G W(b).
$$

The last factor is positive. The [conclusion](SourcePolyTest.lean) permits either test at each of an unbounded set of lengths. This hypothesis would give a single transition. It remains open.

## Exact finite calculations

The [results](verification.log) cover $1\le n\le14$, with $m=2^n$, the vacuum source and the full coordinate sum. At $n=14$ all **16,384** adjacent comparisons are strict and all $S_0,\ldots,S_{16383}$ are positive. The alternative denominator formed from only the vacuum coordinate fails 589 comparisons at $n=12$ and 1,716 at $n=13$. At $n=14$ it has **659 strictly negative coefficients**, at degrees 4,321 through 4,979, and fails 4,122 adjacent comparisons, at indices 4,600 through 8,721. Those failures concern the coefficient test alone. The full sum still passes with the same source and the same $P$.

The [existing generator](../krylov/rescale.cpp) proposes $P$. Since $G^2=(n+1)I$, the [column program](column.cpp) works downwards using

$$
 (n+1)V_j=G\big(P_{j+1} f-D(0)V_{j+1}\big).
$$

It checks all divisions and the final residual. The low bit in its row index is the first bit of the cut. The [integer auditor](table.py) checks the adjacent comparisons and records digests of the input polynomial and the two readouts. The digests of the input polynomials agree with the [full polynomial digests](../krylov/verification.log). The C++ and Python results are separate from the Lean proof of the general test.

## Reproduce

From the B28 directory with the pinned Lean toolchain,

```sh
lake build Kitaev.Cut.Transitions
lake env python3 -B extensions/sourcepoly/check.py
```

The [checker](check.py) builds the [direction dependency](../localize/CutDirection.lean), audits 24 statements and replays 66 declarations from the five new modules.

For the independent integer calculation use a C++20 compiler, GMP, OpenMP and Python 3. The largest case can take several hours on one core.

```sh
g++ -std=c++17 -O3 -fopenmp extensions/krylov/rescale.cpp -lgmp -o polynomial
g++ -std=c++20 -O3 extensions/sourcepoly/column.cpp -lgmp -o column
OMP_NUM_THREADS=1 nice -n 10 python3 -B extensions/sourcepoly/table.py \
  ./polynomial ./column 1 2 3 4 5 6 7 8 9 10 11 12 13 14 > result.log
cmp result.log extensions/sourcepoly/verification.log
```
