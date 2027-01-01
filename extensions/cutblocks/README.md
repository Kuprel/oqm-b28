# Checking a cut certificate one block at a time

[Main theorem](CutBlocksRoot.lean) · [Action across blocks](CutBlocksAction.lean) · [Intermediate vector](CutBlocksEquality.lean) · [Kernel replay](records/replay.log)

The [packed checker](../cuttest/README.md) represents a whole vector as one integer. To reduce peak memory, split $n=k+c$ bits into a prefix of $c$ bits and a suffix of $k$ bits. Fixing the prefix selects a block of $2^k$ entries. [Theorem `of_blocks`](CutBlocksRoot.lean) proves that the scalar checks together with a separate test of every block imply uniqueness of the positive cut root, an explicit enclosure and a positive derivative pairing.

## How the matrix acts

The first bit is least significant. Write $v=(v_0,v_1)$ for the split of a vector at this bit, put $B=pG+LD_0$, let $B'$ be the same charge on one fewer bit and let $T$ flip the first remaining bit. The two output vectors are

$$
B'v_0+p v_1,\qquad p v_0-B'v_1-2L T v_1 .
$$

[The recurrence](CutBlocksAction.lean) handles both cases for $T$. If the prefix still has a bit, the flip selects a different block. If no prefix bit remains, the flip permutes slots inside a block. At the leaves [shifted masks](CutShiftMask.lean) compute the same [charge](CutShiftCharge.lean) as the full-vector method. Lean proves these identities before testing any numerical data.

[Range and vacuum checks](CutBlocksInput.lean) apply to the original vector, followed by the [box and slope inequalities](CutBlocksBox.lean). For the squared action the [intermediate check](CutBlocksEquality.lean) reconstructs the entire vector $Bz$ from its blocks before it is used a second time. The vacuum adjustment applies only to the zero slot of the zero block.

## Verify

From the B28 directory with the pinned toolchain,

```sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/cutblocks/check.py
```

The checker audits [39 statements](CutBlocksAudit.lean) and replays 167 declarations in nine modules. The underlying [integer estimates](../cuttest/CutTestBounds.lean) require at most 30 free bits. Existence of the required certificates at unbounded sizes is open.
