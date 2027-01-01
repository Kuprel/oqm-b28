# Lean checker for the three-vector cut certificates

[Final theorem](CutTestGap.lean) · [Input bounds](CutTestBox.lean) · [Slopes and residuals](CutTestSlope.lean) · [Data reader](CutTestLoad.lean) · [Kernel replay](records/replay.log)

[Theorem `enclosed`](CutTestGap.lean) converts a single Boolean equality into three conclusions about the signed charge $D_t$ on $n$ free bits.

1. Exactly one positive $t$ satisfies $\det D_t=0$.
2. Every such $t$ satisfies $|2^{96}t-p|<h$.
3. For every corresponding positive unit kernel vector $u$ one has $u^\top G u>0$.

The checker accepts sizes through 30. This is a bound used in the [integer estimates](CutTestBounds.lean). Each individual case still requires its own data and proof of the Boolean equality. The general [three-vector theorem](../cutbarrier/CutBarrierScale.lean) has no size cap.

## How the check works

The format of the proposed vectors is described [here](../cutdata/README.md). The [packed arithmetic](../cutbits/README.md) uses 352 bits per slot. The two nonnegative vectors are stored as given, and the signed correction gets an offset of $2^{127}$. A fourth packed number proposes the intermediate vector $Bz$ with offset $2^{236}$, where $B=pG+2^{96}D_0$. The checker proves the defining equality in every coordinate by bounding all digits and using uniqueness of the radix expansion. It then applies $B$ to this intermediate vector and checks the gap away from the vacuum. Adding $2^{342}$ at index zero allows the same mask to test every slot without constraining the vacuum.

All strict integer comparisons use a margin of one. [The cast argument](CutTestInteger.lean) transfers the inequalities to real vectors and applies the barrier proof. Neither the data reader nor the numerical procedure proposing the inputs is assumed correct. The checker can use arbitrary natural numbers as its four packed inputs.

## Verify

From the B28 directory with the pinned Lean toolchain,

```sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/cuttest/check.py
```

This rebuilds the modules, audits [19 statements](CutTestAudit.lean) and replays 100 declarations in six modules.
