# A unique positive cut root through 21 free bits

[Combined theorem](CutNextResult.lean) · [21-bit proof](CutNextN21.lean) · [Axiom audit](CutNextAudit.lean) · [Kernel replay](records/replay.log)

For every $0\le n\le 21$, Lean proves that the signed cut with $n$ free bits has exactly one positive real root of $\det D_t=0$. At the root every positive unit kernel vector $u$ satisfies $u^\top G u>0$. The proof uses the [result through 20 bits](../cutgrid/CutGridResult.lean) and one new certificate with 2,097,152 coordinates. Its exact enclosure is

$$
|2^{96} t - 20450776245806005219334602489| < 131072.
$$

The center is about $0.25812508578782225$ and the radius is less than $1.655\times10^{-24}$. These numbers describe the 22-site cut. The [single-transition criterion](../cutbarrier/CutBarrierRoot.lean) would need control of an unbounded sequence of sizes.

## Reproduction

From the B28 directory with the pinned Lean toolchain, Python 3.12, NumPy 2 and SciPy,

```sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/cutnext/check.py
```

The [checker](check.py) rebuilds the prerequisites, generates the certificate in a temporary directory, audits 134 statements and replays 269 declarations in the two new modules. Allow around 35 GB of memory for the full rebuild, which includes the 18-bit proof. The separate 21-bit compilation took under 8 GB in the reference run.

## How the data are checked

The [generator](prepare.py) reuses the [three-vector proposer](../cutdata/propose.py). It fixes the center, the radius and the slope bound $10^{29}$, keeps the proposed $w,y$ and multiplies $z$ by the ceiling of the ratio of the new radius to the proposed one. This lets the source specify the exact interval while leaving the 96 MiB of certificate data out of version control. Different floating-point libraries can give different proposals. The [integer verification](../cutdata/verify.py) and the proof must accept each new proposal.

The [reader](../cutgrid/CutBlocksData.lean) supplies packed literals. Lean checks them in 128 blocks of 16,384 coordinates each, using the [block test](../cutblocks/CutBlocksRoot.lean) for all interactions between blocks. Changing the numerical proposal cannot relax the theorem or the exact tests.

The [replay log](records/replay.log) also records two external checks. The first confirms all barrier inequalities by integer arithmetic. The [second](../cutlocal/signs.py) checks both [local signs](../cutlocal/README.md) on each of the 1,048,576 suffixes. The respective lower bounds in billionths are 641,561,367 and 70,574,630 in the recorded run. The Lean proof of root uniqueness uses the block test alone.
