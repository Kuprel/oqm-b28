# Strict local slope comparisons for 22 and 23 sites

[Theorems for both lengths](RiseBitsPair.lean) · [Axiom audit](RiseBitsAudit.lean) · [Kernel replay](records/replay.log)

For every positive determinant root on a cut with 21 or 22 free bits, and every positive unit kernel vector $u$, the local slopes $w_i=u^\top\gamma_i u$ satisfy

$$
0<w_i,\qquad w_i=w_{n-i},\qquad 2i+1<n\ \Longrightarrow\ w_i<w_{i+1}.
$$

This extends the [proof through 21 sites](../risemore/README.md) by two lengths. The [same statement](../risebits/RiseBitsShape.lean) also gives strict ordering of the reflected bond terms and positivity of the [bond moment](../bondmoment/README.md). Proving the comparison for arbitrarily large cuts would resolve the remaining single-transition question.

## From samples to inequalities

The checker regenerates the data for [22 sites](../cutnext/README.md) and [23 sites](../cutplus/README.md) in blocks of 16,384 coordinates. Both proofs use the [same error estimate](../risebits/RiseBitsError.lean). The table gives the smallest increase on each strictly increasing half in the integer samples $\lfloor W^\top\gamma_i W/2^{204}\rfloor$. A difference of five suffices.

| Sites | Free bits | Smallest sample increase |
| --- | --- | --- |
| 22 | [21](RiseBitsN21.lean) | 15,901 |
| 23 | [22](RiseBitsN22.lean) | 7,717 |

## Reproduction

With the base library built, run this command from the repository root.

~~~sh
nice -n 10 lake env python3 -B extensions/risehigh/check.py
~~~

The checker rebuilds the prerequisites from source, audits 27 statements and replays 54 declarations in three new modules. Allow 48 GiB of memory for the full rebuild.
