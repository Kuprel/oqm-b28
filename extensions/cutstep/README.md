# A unique positive cut root through 23 free bits

[Combined theorem](CutStepResult.lean) · [23-bit proof](CutStepN23.lean) · [Axiom audit](CutStepAudit.lean) · [Kernel replay](records/replay.log)

For every $0\le n\le 23$, Lean proves that the signed cut with $n$ free bits has exactly one positive real root of $\det D_t=0$. At the root every positive unit kernel vector $u$ satisfies $u^\top G u>0$. The proof uses the [result through 22 bits](../cutplus/CutPlusResult.lean) and one new certificate with 8,388,608 coordinates. Its exact enclosure is

$$
|2^{96} t - 19953373174076499632263372645| < 131072.
$$

The center is about $0.25184697638903425$ and the radius is less than $1.655\times10^{-24}$. These numbers describe the 24-site cut. The [single-transition criterion](../cutbarrier/CutBarrierRoot.lean) would need control of an unbounded sequence of sizes.

## Reproduction

From the B28 directory with the pinned Lean toolchain, Python 3.12, NumPy 2 and SciPy,

```sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/cutstep/check.py
```

The [checker](check.py) rebuilds the prerequisites, generates the 21-bit, 22-bit and 23-bit certificates in a temporary directory, audits 518 statements and replays 1037 declarations in the two new modules. Allow around 35 GB of memory for the full rebuild, which includes the 18-bit proof. The checker also needs several GiB of temporary disk space. Set `TMPDIR` to a filesystem with enough free space.

## How the data are checked

The [generator](prepare.py) uses a [direct construction of the sparse square](direct.py) with the [three-vector proposer](../cutdata/propose.py). This avoids forming a large intermediate sparse product on 23 bits. It fixes the center, the radius and the slope bound $10^{29}$, keeps the proposed $w,y$ and multiplies $z$ by the ceiling of the ratio of the new radius to the proposed one. This lets the source specify the exact interval while leaving the 384 MiB of certificate data out of version control. Different floating-point libraries can give different proposals. The [integer verification](../cutdata/verify.py) and the proof must accept each new proposal.

The [reader](../cutgrid/CutBlocksData.lean) supplies packed literals. Lean checks them in 512 blocks of 16,384 coordinates each, using the [block test](../cutblocks/CutBlocksRoot.lean) for all interactions between blocks. Changing the numerical proposal cannot relax the theorem or the exact tests.

The [replay log](records/replay.log) also records two external checks at each of the last three sizes. The first confirms all barrier inequalities by integer arithmetic. The [second](../cutlocal/signs.py) checks both [local signs](../cutlocal/README.md) on each of the 4,194,304 suffixes for 23 bits. The respective lower bounds in billionths are 625,206,927 and 67,230,942 in the recorded run. The Lean proof of root uniqueness uses the block test alone.
