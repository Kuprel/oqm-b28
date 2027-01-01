# A unique positive cut root through 24 free bits

[Combined theorem](CutMoreResult.lean) · [24-bit proof](CutMoreN24.lean) · [Axiom audit](CutMoreAudit.lean) · [Kernel replay](records/replay.log)

For every $0\le n\le 24$, Lean proves that the signed cut with $n$ free bits has exactly one positive real root of $\det D_t=0$. At the root every positive unit kernel vector $u$ satisfies $u^\top G u>0$. The proof uses the [result through 23 bits](../cutstep/CutStepResult.lean) and one new certificate with 16,777,216 coordinates. Its exact enclosure is

$$
|2^{96} t - 19730767066518441448944702418| < 131072.
$$

The center is about $0.24903729230077865$ and the radius is less than $1.655\times10^{-24}$. These numbers describe the 25-site cut. The [single-transition criterion](../cutbarrier/CutBarrierRoot.lean) would need control of an unbounded sequence of sizes.

## Reproduction

From the B28 directory with the pinned Lean toolchain, Python 3.12, NumPy 2, SciPy and a C++17 compiler supporting signed 128-bit integers,

```sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/cutmore/check.py
```

The [checker](check.py) rebuilds the prerequisites, generates the 21-bit, 22-bit, 23-bit and 24-bit certificates in a temporary directory, audits 1,030 statements and replays 2061 declarations in the two new modules. Allow at least 40 GB of memory for the full rebuild, which includes the 18-bit proof. The checker also needs several GiB of temporary disk space. Set `TMPDIR` to a filesystem with enough free space where the temporary shared library can be loaded.

## How the data are checked

The [generator](prepare.py) calls a [matrix-free solver](speed.py) with a small [C++ kernel](kernel.cpp). It applies the charge and its square directly, without storing a sparse matrix. Only the arithmetic checks and proof determine acceptance. The normalization fixes the center, the radius and the slope bound $10^{28}$, keeps the proposed $w,y$ and multiplies $z$ by the ceiling of the ratio of the new radius to the proposed one. This lets the source specify the exact interval while leaving the 768 MiB of certificate data out of version control. Different floating-point libraries can give different proposals. The [integer verification](../cutdata/verify.py) and the proof must accept each new proposal.

The [reader](../cutgrid/CutBlocksData.lean) supplies packed literals. Lean checks them in 1,024 blocks of 16,384 coordinates each, using the [block test](../cutblocks/CutBlocksRoot.lean) for all interactions between blocks. Changing the numerical proposal cannot relax the theorem or the exact tests.

The [replay log](records/replay.log) also records two external checks at each of the last four sizes. The first confirms all barrier inequalities by integer arithmetic. The [second](../cutlocal/signs.py) checks both [local signs](../cutlocal/README.md) on each of the 8,388,608 suffixes for 24 bits. The respective lower bounds in billionths are 587,183,803 and 61,296,673 in the recorded run. The Lean proof of root uniqueness uses the block test alone.
