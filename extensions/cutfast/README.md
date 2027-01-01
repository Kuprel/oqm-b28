# Every signed cut through eighteen free bits has one positive root

[Combined theorem](CutFastResult.lean) · [17 bits](CutFastN17.lean) · [18 bits](CutFastN18.lean) · [Kernel replay](records/replay.log)

For every $0\le n\le18$ the matrix $D_t$ on $n$ free bits has determinant zero at precisely one positive $t$. For every corresponding positive unit kernel vector $u$, Lean also proves $u^\top G u>0$ where $G$ is the parameter derivative of the charge. This extends the [theorem through 16 bits](../cutseq/CutSeqResult.lean). At 18 bits the root satisfies

$$
|2^{96}t-21363928830166890832383805179|<488.
$$

The finite cut parameter here is $t=1/\alpha-2$. This interval does not give a new bound on the thermodynamic transition.

## Computation

The two certificate files match the SHA-256 digests in the [integer run](../cutdata/verification.log). The [data reader](CutFastLoad.lean) uses repeated shifts to propose the auxiliary vector. Splitting the verification into seven Boolean equalities per size keeps peak memory below that of a single joint calculation. The [checker in Lean](../cuttest/CutTestGap.lean) verifies all seven, including the defining equality for the proposed vector.

From the B28 directory with the pinned toolchain,

```sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/cutfast/check.py
```

The script rebuilds the prerequisites, audits [21 statements](CutFastAudit.lean) and replays 47 declarations in four modules. Allow about 35 GB of available memory. The block method in [cutblocks](../cutblocks/README.md) reduces the memory needed for subsequent sizes.
