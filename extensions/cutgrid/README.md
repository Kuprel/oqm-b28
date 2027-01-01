# One positive root for every signed cut through twenty free bits

[Combined theorem](CutGridResult.lean) · [19 bits](CutGridN19.lean) · [20 bits](CutGridN20.lean) · [Kernel replay](records/replay.log)

Lean proves that for each $0\le n\le20$ there is exactly one real $t>0$ with $\det D_t=0$ on the signed cut with $n$ free bits. At that root the charge derivative pairing $u^\top G u$ is strictly positive for every positive unit kernel vector $u$. The proof includes the [smaller sizes](../cutfast/CutFastResult.lean). The two new enclosures are

| Free bits | Coordinates | $p$ | $h$ |
| ---: | ---: | ---: | ---: |
| 19 | 524,288 | 21033277325441108131729582431 | 3557 |
| 20 | 1,048,576 | 20730023004161624906016964917 | 2902 |

The exact inequalities are $|2^{96}t-p|<h$. At 20 bits the radius in the cut parameter is less than $3.67\times 10^{-26}$. The parameter $t=1/\alpha-2$ is for the finite cut. Neither the radius nor the interval is an error estimate for the transition of the infinite chain. The [unbounded-size implication](../cutbarrier/CutBarrierRoot.lean) still requires new work.

## Proof at the largest size

Each block fixes six bits and varies the remaining fourteen. The proof checks 64 blocks, with 16,384 entries each. [The general block argument](../cutblocks/README.md) accounts for all terms that connect different blocks. The [input reader](CutBlocksData.lean) builds the four arrays of packed literals. Their validity is proved in Lean, including the intermediate vector used to compute the square of the charge. The 19-bit proof uses 32 blocks of the same length.

From the B28 directory with the pinned toolchain,

```sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/cutgrid/check.py
```

The script rebuilds all prerequisites, audits [105 statements](CutGridAudit.lean) and replays 221 declarations in four modules. The individual 19- and 20-bit checks used less than 8 GB each in the reference run. Allow around 35 GB for the complete rebuild because the earlier 18-bit proof is included.

## Independent integer check

The $w$ file includes the 64-byte header. Concatenating the three files reconstructs the input to the [separate Python checker](../cutdata/verify.py). From the B28 directory, using Bash,

```sh
dest=$(mktemp -d)
for n in 19 20
do
  cat extensions/cutgrid/cut"$n"-{w,y,z}.bin > "$dest/cut$n.bin"
done
nice -n 10 python3 -B extensions/cutdata/verify.py "$dest" 19 20
```

Compare the hashes with the [recorded computation](../cutdata/verification.log).
