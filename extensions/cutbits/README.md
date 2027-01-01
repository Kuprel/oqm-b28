# Packed arithmetic for the signed cut in Lean

[Charge evaluation](CutBitsAction.lean) · [Matrix identity](CutBitsSum.lean) · [Order test](CutBitsOrder.lean) · [Kernel replay](records/replay.log)

These lemmas make it possible to check the [three-vector test](../cutbarrier/README.md) with whole-vector integer operations. No matrix is materialized. The [index map](CutBitsIndex.lean) sends the vacuum to zero and makes the first recursion bit least significant.

For a vector $v$ of length $2^n$ write $A_{jk}v(x)$ for $v$ with bit $k$ flipped at $x$, multiplied by the parity sign of the first $j$ bits of $x$. Bit $n$ is a dummy, so flipping it leaves $x$ unchanged. The formula proved in [mix_sum](CutBitsSum.lean) is

$$
(pG+LD_0)v=\sum_{j=0}^{n-1}\left[p A_{jj}v+L(A_{j+1,j+1}v-A_{j,j+1}v)\right]+(p-L)A_{nn}v.
$$

[Bit masks](CutBitsMask.lean), [parity signs](CutBitsParity.lean) and [shifts](CutBitsFlip.lean) implement each term across all coordinates. With radix $B=2^s$ define $E(v)=\sum_i B^i v_i$. The theorem [ev_mix](CutBitsAction.lean) proves that `charge s n X p L` equals $E((pG+LD_0)v)$ when $v$ is the vector of $s$-bit digits of $X$ and $0\le X<B^{2^n}$. Signed values can be handled by subtracting the charge of a constant offset.

The [order test](CutBitsOrder.lean) uses $s=352$. It checks that $E(v)$ is nonnegative and fits in $2^n$ slots with every high bit clear. Provided $|v_i|\le 2^{344}$, each $v_i$ equals the corresponding digit. The difference has magnitude strictly below $B$ at every position, so [uniqueness of the expansion](CutBitsEval.lean) rules out hidden carries. This proves all entries are nonnegative.

## Verification

From the B28 directory with the pinned Lean toolchain,

```sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/cutbits/check.py
```

The script audits [64 statements](CutBitsAudit.lean) and replays 203 declarations in eight modules. The scope here is the arithmetic, independently of any particular vector data.
