# Integer certificates at four and five sites

The [two-matrix test](../words/README.md) compares two powers of the shifted square of the signed charge. A stronger version allows every word in the two integer matrices $A$ and $B$. Here Lean verifies this stronger statement at two more sizes.

| Free bits $n$ | Sites | Coordinates | Generating vectors | Ordered pair checks | Lean theorem |
| ---: | ---: | ---: | ---: | ---: | --- |
| 3 | 4 | 8 | 17 | 289 | [every_word3](RayBits3.lean) |
| 4 | 5 | 16 | 137 | 18,769 | [every_word4](RayBits4.lean) |

These proofs have **no cutoff on the number of matrix factors**. They fix the chain size. One and two free bits are covered by [the first two examples](../words/ProductExamples.lean). No construction at arbitrarily many sites has been proved.

## What is checked

Let $r_i$ denote the vectors in a row of the table. The first vector is the vacuum $\delta$. Both $Ar_i$ and $Br_i$ are nonnegative rational combinations of the vectors, and $r_j^\top G r_i\ge0$ for every $i,j$, with $G$ the comparison matrix. The columns themselves may contain negative integers.

The coefficient lists use a positive denominator $q$ and pairs $(a,j)$ with $a$ a natural number. For example, the list for $Ar_i$ must satisfy the integer identity

$$
q Ar_i = \sum_{(a,j)} a r_j .
$$

[RayCube](RayCube.lean) proves the correctness of recursive sums and universal checks on the binary cube. [RayBlend](RayBlend.lean) checks the sparse sums and converts these finite identities into a [certificate](../words/ProductClosure.lean). All numerical data in each Lean module are checked by kernel reduction. The search for vectors is outside the trusted calculation.

Since the cone spanned by the vectors is invariant, induction covers all pairs of words. In particular [the comparison theorem](../words/ProductSecant.lean) gives $s_b-s_a\ge b-a$ for every $0<a\le b$ at these sizes. This implies uniqueness of the positive root of the two-pin determinant.

## Finding the vectors

The first $n+1$ vectors are indicators of configurations with the first $n-j$ bits fixed at zero, for $0\le j\le n$. In recursive cube order they consist of $2^j$ ones followed by zeros. A useful starting set adds signed perturbations of a positive combination of these vectors. Each perturbation has zero sum on the block with a given first occupied bit. Within the block the signs are Walsh characters.

For the three-bit example the coefficients of the central combination are $(11,4,4,5)$. The perturbations have amplitude 8 on the block of size two and 6 on the block of size four. For four bits the coefficients are $(18,13,7,7,6)$, and the amplitudes are $14,19,11$ on the three blocks of sizes two, four and eight. The remaining vectors were found by taking images under $A$ and $B$ that were outside the current cone. Solving for nonnegative weights helps propose the combinations. The proof only needs their exact integer identities.

## Verification

With the project's Lean toolchain and mathlib on the search path, run this from the repository root.

~~~sh
python3 -B extensions/rays/check.py
~~~

The [replay](records/replay.log) checked 206 declaration types across 17 modules with no skipped entries. The [axiom audit](records/axioms.txt) covers all 19 statements of this extension.
