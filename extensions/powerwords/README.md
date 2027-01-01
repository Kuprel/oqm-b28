# Two integer matrices and a signed bond

[Blocks](PowerWordsBlocks.lean) · [Selecting words](PowerWordsChoose.lean) · [Starting vectors](PowerWordsSeeds.lean) · [Negative pairs](PowerWordsWitness.lean) · [Bulk criterion](PowerWordsTest.lean) · [Narrower range](PowerWordsRange.lean) · [Replay](records/replay.log)

Here is a sufficient test for a single bulk transition with no unknown couplings, roots or eigenvectors in the test itself. It uses two matrices with nonnegative integer entries at each size. The entries of the matrices in Lean are real numbers given by the integer block recursions below.

## The matrices

Start with $A_0=1$, $B_0=0$. Let $T_n$ flip the first bit, and let $J_n$ flip the first two bits, using whichever bits are present. Both are the identity for $n=0$. With the first bit indexing the two blocks, use

$$
 A_{n+1}=\begin{pmatrix}A_n+4I&0\\0&A_n+4J_n\end{pmatrix},
 \qquad
 B_{n+1}=\begin{pmatrix}B_n+2I&T_n\\T_n&B_n\end{pmatrix}.
$$

A word applies the indicated matrices in order, starting either from $\delta_0$, the unit vector at the empty configuration, or from the vector of all ones.

A second option is to use the two matrices

$$
 C_n=250A_n+49B_n,\qquad E_n=25A_n+9B_n.
$$

## The test

For $0<i$ with $2i<n$, use the signed bond $S_i=Z_0\cdots Z_{i-1}X_{i+1}$. Here $X_n=I$. The unsigned $J_n$ in the block recursion above is a different matrix.

Fix either alphabet $(A_n,B_n)$ or $(C_n,E_n)$. At arbitrarily large $n$, check each such bond $i$. Choose a starting vector for each side. At arbitrarily large word lengths $j$, require that **every pair** of words of length $j$ gives output vectors $x,y$ satisfying

$$
  x^\top S_i y\ge0.
$$

The two words can be completely different. The starting vectors may depend on $n,i$. Lean proves that this criterion would force the density to vanish from its first zero through $1/2$. Establishing the criterion at unbounded sizes remains open.

## What reentry would imply

A return to positive density would give a common bond $i$ at each sufficiently large $n$ at which **both** alphabets must fail. For every choice of starting vectors, for every pair of sufficiently large word lengths $j,k$, there would be a pair of words of the stated lengths with a strictly negative result.

To see this, the [weak bond argument](../weakbond/README.md) supplies $t$ and a positive unit kernel vector $u$ with $u^\top S_i u<0$. The matrix for [iteration from the empty configuration](../anchorpower/README.md) satisfies

$$
 M_n(t)=A_n+2tB_n=\frac{9-50t}{1025}C_n+\frac{500t-49}{1025}E_n.
$$

Both coefficients in the last expression are nonnegative throughout $49/500\le t\le9/50$. The [bound on the first root](../interval98/README.md) and the limiting bound on the last root place all interior roots in this interval for every sufficiently large $n$.

The normalized powers from either starting vector converge to positive multiples of $u$. The constant vector follows from the empty vector by the transposed Walsh transform and a positive scale factor. Independent convergence therefore gives strict negativity for all sufficiently large exponents on the two sides. Expanding a power of either nonnegative linear combination gives a sum of words with nonnegative weights. A strictly negative sum requires at least one strictly negative pair.

## Reproduction

With the base Lean library and the dependencies through [Interval98](../interval98/README.md) built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/powerwords/check.py
~~~

The checker rebuilds the additional dependencies, audits 21 statements and replays 71 declarations across six new modules.
