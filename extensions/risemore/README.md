# Strict local slope comparisons through 21 sites

[Combined theorem](RiseBitsGrid.lean) · [Axiom audit](RiseBitsAudit.lean) · [Kernel replay](records/replay.log)

For every positive determinant root on a cut with 3 through 20 free bits, and every positive unit kernel vector $u$, the local slopes $w_i=u^\top\gamma_i u$ satisfy

$$
0<w_i,\qquad w_i=w_{n-i},\qquad 2i+1<n\ \Longrightarrow\ w_i<w_{i+1}.
$$

This extends the [proof through 17 sites](../risebits/README.md) by four lengths. The [same statement](../risebits/RiseBitsShape.lean) also gives strict ordering of the reflected bond terms and positivity of the [bond moment](../bondmoment/README.md). Proving the comparison for arbitrarily large cuts would resolve the remaining single-transition question.

## From samples to inequalities

The first two new proofs use the [single packed vector](../cutfast/README.md). The other two use the [block representation](../cutgrid/README.md) with 16,384 coordinates per block. Both feed the [same error estimate](../risebits/RiseBitsError.lean). The table gives the smallest increase on each strictly increasing half in the integer samples $\lfloor W^\top\gamma_i W/2^{204}\rfloor$. A difference of five suffices.

| Sites | Free bits | Smallest sample increase |
| --- | --- | --- |
| 18 | [17](RiseBitsN17.lean) | 18,302 |
| 19 | [18](RiseBitsN18.lean) | 8,758 |
| 20 | [19](RiseBitsN19.lean) | 16,944 |
| 21 | [20](RiseBitsN20.lean) | 8,171 |

## Reproduction

With the base library built, run this command from the repository root.

~~~sh
nice -n 10 lake env python3 -B extensions/risemore/check.py
~~~

The checker rebuilds the prerequisites from source, audits 49 statements and replays 98 declarations in five new modules. Allow 40 GiB of memory for the full rebuild.
