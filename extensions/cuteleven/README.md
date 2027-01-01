# Unique positive root through eleven free bits in Lean

[Root theorem](CutElevenRoot.lean) · [Input](p11.txt) · [Construction](CutElevenData.lean) · [Batch checks](CutElevenRows.lean) · [Kernel replay](records/replay.log)

For each $0\le n\le 11$, the [signed cut](../../Kitaev/Cut/Cube.lean) has exactly one $t>0$ with $\det D_n(t)=0$. The theorem `unique11` includes all positive real $t$. The index counts **free bits**, so the largest case represents a cut on twelve sites. Periodic-ring energy comparisons are a separate family of results.

## Verification

The [previous proof](../packedcut/README.md) covers zero through ten free bits and proves the general arithmetic criterion. At eleven free bits the matrix has $2^{11}=2048$ coordinates. The [generator](../packedcut/PackedCutData.lean) reads the proposed scalar coefficients from lowest to highest degree and produces a packed polynomial column. The input agrees with the SHA-256 digest in the [determinant calculation](../krylov/verification.log). The theorem does not rely on that calculation or on the digest.

The [batch lemma](CutElevenParts.lean) splits the coordinate checks by the first five bits. This gives 32 groups of 64 rows. Each row holds 2,048 signed coefficients in base $2^{5872}$ with bias $2^{5858}$. Lean checks the size bounds and the signed recurrence for **4,194,304 entries**. It also checks the sum of all rows, positivity and **2,048 strict comparisons** of adjacent coefficients. The resulting quotient is strictly increasing on the positive real axis and vanishes at exactly the positive singularities of the cut.

The [unbounded-size criterion](../packedcut/PackedCutCases.lean) would give a single transition from certificates at arbitrarily large lengths. The finite result here leaves that step open.

## Reproduce

Run from the B28 directory with the pinned Lean toolchain. Allow about 32 GiB of available RAM and at least 5 GiB of temporary space.

```sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/cuteleven/check.py
```

The [checker](check.py) rebuilds the prerequisites, audits [41 statements](CutElevenAudit.lean) and replays 85 declarations from the four new modules. The proof uses kernel reduction for the arithmetic.
