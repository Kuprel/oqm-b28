# Signed dot products in the Lean kernel

[Coefficient recovery](CutDotDigit.lean) · [Product](CutDotProduct.lean) · [Address reversal](CutDotReverse.lean) · [Contraction](CutDotExact.lean) · [Block sum](CutDotBlocks.lean) · [Audit](CutDotAudit.lean) · [Replay](records/replay.log)

This is arithmetic for checking local slopes of the signed open cut. It works with the [packed representation](../cutbits/README.md) and the [block representation](../cutblocks/README.md). The result holds for every input that satisfies the stated size bounds.

## One multiplication per block pair

Fix $n\le30$, $m=2^n$ and $B=2^{352}$. Suppose $v,w$ have $m$ integer entries with $|v_iw_j|\le2^{226}$ for every pair. Multiply the two integers

$$
P=\left(\sum_i B^{m-1-i}v_i\right)\left(\sum_j B^j w_j\right).
$$

At degree $m-1$ the coefficient is $d=\sum_i v_iw_i$. Every higher term is a multiple of $B^m$. The lower terms have combined magnitude at most $m^2 2^{226} B^{m-2}$ for $m>1$. For $m=1$ there are no lower terms. Thus rounding $P/B^{m-1}$ to the nearest integer and taking a centered residue modulo $B$ recovers $d$ exactly. [Theorem dot](CutDotExact.lean) proves the formula including the case of signed entries.

A packed vector already stores the second ordering. For the first, reverse the digits by flipping each bit in their addresses. [Theorem reversed](CutDotReverse.lean) proves this using the existing permutation masks.

## Application to cut directions

For a block of $2^k$ entries, [theorem pair](CutDotExact.lean) permits a parity sign from the first $j$ bits and a flip of bit $i$ on the second vector. Index $k$ means no flip. Both vectors must satisfy the 112-bit input test.

For blocks indexed by $c$ further bits, [theorem total_ok](CutDotBlocks.lean) computes $w^{\mathsf T}\gamma_i w$ for the full vector. A flipped bit in the block index pairs different blocks. A flipped bit in a block uses a permutation within that block. Subtraction at each preceding bit gives the parity sign. This arithmetic alone makes no claim about the sign of the final value.

## Reproduction

With the base Lean library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/cutdot/check.py
~~~

The checker rebuilds dependencies, audits 19 theorems and replays all 100 declarations in five modules.
