# One positive root at every cut through ten free bits

[Main theorems](PackedCutCases.lean) · [Certificate](PackedCutTest.lean) · [Soundness](PackedCutResult.lean) · [Largest case](PackedCutCase10.lean) · [Kernel replay](records/replay.log)

For every $0\le n\le 10$, Lean proves that there is **exactly one** $t>0$ with $\det D_n(t)=0$. Here $n$ counts the free bits in the [signed cut](../../Kitaev/Cut/Cube.lean), and $t=1/\alpha-2$. The proof covers the whole positive real axis. It uses [one polynomial column](../sourcepoly/README.md) and includes the arithmetic for each size.

The theorem `single_of_checked` would imply a single transition from certificates at arbitrarily large sizes. The eleven examples leave that hypothesis open.

## What Lean checks

Write $G=D_n(1)-D_n(0)$, $m=2^n$ and let $\delta$ be the unit vector at the empty configuration. A candidate gives two lists of integers $A_j,S_j$ and $m$ columns $V_j$ of length $m$. Set $V_m=0$. The checker verifies

$$
 D_n(0)V_0=A_0\delta,\qquad
 D_n(0)V_{j+1}+G V_j=A_{j+1}\delta\quad (0\le j<m),
$$

$$
 S_j=\sum_x V_j(x),\qquad S_m=0,\quad A_m>0,\qquad
 S_j>0,\quad A_{j+1}S_j>A_j S_{j+1}\quad (j<m).
$$

This makes the quotient of the two scalar polynomials strictly increasing at positive arguments. Its denominator is positive, and its zeros coincide with the positive singularities of $D_n$. [Existence](../../Kitaev/Cut/Roots.lean) and strict increase give uniqueness. At $n=10$ the checker verifies **1,024 strict comparisons** and a recurrence on **1,048,576** signed vector entries.

## Why one evaluation is exact

Each column entry has magnitude bounded by $U=2^r$. For a fixed coordinate $x$, store all $m$ values in one natural number with radix $B=2^s$ and digits $V_j(x)+U$. A binary mask bounds every digit at once. [Digit extraction](PackedCutDigit.lean) shows that subtracting the packed bias produces the exact evaluation $\sum_j B^j V_j(x)$. The same procedure works for the two scalar lists of length $m+1$.

The [integer action](PackedCutAction.lean) implements the two blocks of the cut recursively. The checker tests the vector equation at $B$ and the sum over all coordinates at $B$. Coefficients of their residuals have absolute values at most $(7n+5)U$ and $(2^n+1)U$, respectively. Both bounds are strictly below $B$. A vanishing sum with such coefficients has every coefficient zero. Indeed, the first coefficient is divisible by $B$ and has magnitude less than $B$. Remove it, divide by $B$ and repeat. The [residual proof](PackedCutZero.lean) and [sum proof](PackedCutSound.lean) justify this step for signed inputs.

## Reproduce

Use the pinned Lean toolchain from the B28 directory. The largest module used about 25 GiB of memory on the development host.

```sh
lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/packedcut/check.py
```

The [checker](check.py) builds the imported polynomial lemmas, builds 19 modules, audits [48 statements](PackedCutAudit.lean) and replays 206 declarations. It uses no external arithmetic package. The [candidate generator](PackedCutData.lean) reads one coefficient per line, lowest degree first, and builds a tree of literal natural numbers. Each instance then uses `decide +kernel`. An incorrect proposal must still pass the proved certificate predicate.

For $n=0$ the input is $t-1$. For $1\le n\le 10$ the input files have the full-polynomial digests recorded in the [separate integer calculation](../krylov/verification.log). Lean requires no assertion about how those inputs were found.
