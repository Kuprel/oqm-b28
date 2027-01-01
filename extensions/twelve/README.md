# A twelve-bit comparison by square blocks

[Main theorem](LaneComplete12.lean) · [Block checks](LaneTile.lean) · [Assembly](LaneSquare.lean) · [Replay](records/replay.log)

The [one-pin](../splice/SpliceArm.lean) signed ground value $s_{12}(t)=t\,\mathrm{signal}(t,12)$ is strictly increasing on $[0.098,0.174]$. This extends the computations for [one through seven](../conetest/README.md), [eight and nine](../lane/README.md) and [ten and eleven](../network/README.md) free bits. It does not prove the unbounded-size statement needed for the single transition.

## Matrix and proof

The [binary file](rows12.bin) contains $4096^2$ natural numbers in the [three-byte format](../network/README.md). The [Lean reader](LaneBinary12.lean) defines a table of packed rows. The numerical search and rounding used the same procedure as at ten and eleven bits. In a separate integer evaluation, the smallest margin after rounding was $6{,}057{,}984$ on the $10^{13}$ scale. The theorem requires a positive margin.

To limit peak memory, partition each address by its two leading bits. For each row range $P$ and column range $Q$ take the corresponding square of each of the [packed products](../lane/LaneProduct.lean). The [restriction lemma](LaneTile.lean) proves the equality of the extracted entries with the full matrix entries. The [transpose calculation](../network/LaneTurn.lean) uses the opposite square $Q$ by $P$. The test checks all four choices of endpoints in every square below.

| Row prefix | 00 | 01 | 10 | 11 |
| --- | --- | --- | --- | --- |
| 00 | [00,00](LaneTest12_0000.lean) | [00,01](LaneTest12_0001.lean) | [00,10](LaneTest12_0010.lean) | [00,11](LaneTest12_0011.lean) |
| 01 | symmetry | [01,01](LaneTest12_0101.lean) | [01,10](LaneTest12_0110.lean) | [01,11](LaneTest12_0111.lean) |
| 10 | symmetry | symmetry | [10,10](LaneTest12_1010.lean) | [10,11](LaneTest12_1011.lean) |
| 11 | symmetry | symmetry | symmetry | [11,11](LaneTest12_1111.lean) |

The direction is symmetric. Swapping the addresses also swaps the endpoint choices, so the ten squares suffice. [The assembly proof](LaneSquare.lean) establishes this symmetry and combines the squares. Finally [the comparison theorem](../conetest/ConeTestCompare.lean) applies for arbitrary independently chosen couplings in the interval.

## Verification

The [audit](LaneAudit.lean) covers 24 theorem statements. Independent replay checked 409 declarations across 43 modules. The only three exclusions are compiler-generated recursion helpers for the original integer checker. The mathematical definitions, candidate table and proofs were replayed.

Follow the [synthesis guide](../synthesis/README.md) through the zero interval at $0.098$ with the pinned Lean version. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/twelve/check.py
~~~

The checker accepts `--lake` for another directory of prerequisite outputs. The single-threaded checks run in succession. Allow at least 20 GiB of available memory.
