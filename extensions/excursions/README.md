# Comparing the boundary derivative with integer polynomials

Let $p$ be the first zero of the periodic energy density on $[0,1/2]$. The single-transition question asks whether the density vanishes everywhere on $[p,1/2]$.

An affirmative answer would follow from the following integer inequality. Take $m=n+1$ free bits and $k$ iterations. Write $a_i$ and $b_i$ for the coefficients of the two polynomials defined below.

$$
a_i b_j \ge a_j b_i \qquad (0\le i<j).
$$

The [Lean theorem](ExcursionComparison.lean) needs the inequality for arbitrarily large $n$ and, for each such $n$, arbitrarily large $k$. The choice of $k$ can depend on $n$. In particular, checking just one $k$ at each size would require an additional convergence estimate.

**This inequality remains open.** The [finite checks](records/coefficients.log) cover $1\le m\le13$ and the iteration counts in the table below. The [negative minor theorem](ExcursionComparison.lean) shows that a second transition would force a violation for every sufficiently large $n$ and every sufficiently large $k$ at that $n$.

## The two polynomials

Use the [one-pin charge](../splice/README.md) $C=C_m(t)$, $t=1/\alpha-2$. Let $T$ flip the first bit and $J$ the first pair, with $J=T$ for $m=1$. Define

$$
S=(m+1)(8+6t+t^2)I-C^2,\qquad
U=S+(8+4t)I,\qquad V=S+4(I+J).
$$

The [quadratic terms cancel](../walk/WalkPencil.lean), so both blocks are affine in $t$. Start at the vacuum coordinate vector $\delta$ and set

$$
p_0=\delta,\quad q_0=0,\qquad
p_{k+1}=Up_k,\quad q_{k+1}=Vq_k+2Tp_k .
$$

Each term in $q_k$ contains exactly one step from the ordinary block to the reversed block. The [integer polynomials](ExcursionPencil.lean) are

$$
A_{n,k}=2\langle Tp_k,q_k\rangle,\qquad
B_{n,k}=\langle p_k,p_k\rangle .
$$

The coefficient arrays are in increasing degree, with zeros beyond the degree. The denominator is strictly positive on the positive real axis by the [vacuum overlap](ExcursionRatio.lean).

## Why a comparison would suffice

Let $u$ be the positive unit ground vector with $Cu=su$ and $s>0$. Write $\lambda=(m+1)(8+6t+t^2)+8+4t-s^2$. The [two blocks](ExcursionBlocks.lean) satisfy

$$
0\preceq U\preceq\lambda I,\quad Uu=\lambda u,\qquad
0\preceq V\preceq(\lambda-4t)I,\qquad
\lambda I-V=C^2-s^2I+4((1+t)I-J).
$$

Let $z$ solve $(\lambda I-V)z=2Tu$. The [ordinary iteration](ExcursionPower.lean) retains its overlap with $u$ after scaling. Its squared increments are bounded by the drop in squared norm. Every cluster point therefore lies in the leading eigenspace, which is simple. The [reversed iteration](ExcursionStable.lean) is a strict contraction with a converging input. For each fixed $t>0$ and $n$, the [limits](ExcursionLimits.lean) are

$$
\lambda^{-k}p_k\longrightarrow u(0)u,\qquad
\lambda^{-k}q_k\longrightarrow u(0)z .
$$

Consequently the [quotient](ExcursionRatio.lean) tends to the [boundary derivative](../susceptibility/README.md),

$$
\frac{A_{n,k}(t)}{B_{n,k}(t)}\longrightarrow
\chi_n(t)=2\langle Tu,z\rangle.
$$

For $0<x<y$ the [cross product](ExcursionMinors.lean) is

$$
A(x)B(y)-A(y)B(x)=
\sum_{i<j}(a_i b_j-a_j b_i)(x^i y^j-x^j y^i).
$$

The proposed sign makes every summand nonnegative. Passing to the limit along any unbounded sequence of successful iterations gives $\chi_n(y)\le\chi_n(x)$. The [boundary comparison theorem](../susceptibility/SusceptibilityComparison.lean) finishes the implication if this holds at arbitrarily large lengths.

## Exact finite checks

| Free bits $m$ | Iterations $k$ | Adjacent comparisons |
| --- | --- | ---: |
| 1–4 | 1–160 | 103,040 |
| 5–7 | 1–70 | 14,910 |
| 8–13 | 1–36 | 7,992 |

The [independent script](coefficients.py) uses integer polynomial arithmetic in python-flint 0.9.0. It verifies $\deg A=2k-1$, $\deg B=2k$ and $b_i>0$ through degree $2k$ at every tested pair. Thus the adjacent comparisons imply all the minor inequalities by transitivity of $a_i/b_i$. These finite computations are outside Lean.

For a bit string $x$ with first bit $x_0$, the diagonal of $U$ is $(m+1)(8+6t)+8+4t-4(1+t)|x|$, where $|x|$ counts the ones. A flip at $j,j+1$ has weight $2t+4x_{j-1}$, using $x_{-1}=0$ and omitting the bit beyond the right end. For $V$, subtract $4(1+t)$ from the diagonal and use $x_{-1}=1$. Through six free bits the script checks every column against the signed charge recursion at both $t=0$ and $t=1$.

From the project root, with python-flint installed, run

~~~sh
nice -n 10 python3 -B extensions/excursions/coefficients.py --last 13
~~~

Each [record](records/coefficients.log) gives the number of bits, final iteration, number of adjacent comparisons and SHA-256 of the coefficient rows. The rows alternate $A$ and $B$ in increasing iteration order, with one space between decimal integers and an LF after each row.

## Lean verification

~~~sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/excursions/check.py
~~~

The [checker](check.py) builds and replays 84 modules with 1065 declaration types and audits the axiom lists of 45 new theorems. See the [kernel record](records/replay.log) and [axiom report](records/axioms.txt).
