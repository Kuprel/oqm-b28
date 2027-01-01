# Strict local slope comparisons for 24 sites

[Theorem](RiseBitsStep.lean) · [Integer samples](RiseBitsN23.lean) · [Axiom audit](RiseBitsAudit.lean) · [Kernel replay](records/replay.log)

At the [unique positive root](../cutstep/README.md) on 23 free bits, every positive unit vector $u$ in the kernel has local slopes $w_j=u^\top\gamma_j u$ satisfying

$$
0<w_j,\qquad w_j=w_{23-j},\qquad 2j+1<23\ \Longrightarrow\ w_j<w_{j+1}.
$$

This extends the [previous calculation](../risehigh/README.md). The [shape theorem](../risebits/RiseBitsShape.lean) also gives strict ordering of the reflected bond terms and positivity of the [bond moment](../bondmoment/README.md). The corresponding comparison at arbitrarily large lengths remains open.

## Memory and rounding

The [grouped calculation](RiseBitsSlice.lean) divides the $2^{23}$ coordinates into 16 groups of 524,288. Lean bounds each signed partial product to within $32\cdot 2^{184}$ of its integer estimate times $2^{184}$. The bound propagates through addition, subtraction and doubling. Both ends of each final interval give the same integer quotient on division by $2^{204}$, so this calculation recovers the exact samples

$$
\left\lfloor W^\top\gamma_j W / 2^{204} \right\rfloor.
$$

The smallest increase on the strictly increasing half is 15,091 integer units. Five suffice by the [error bound](../risebits/RiseBitsApprox.lean) on the true kernel vector.

## Reproduction

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/riseplus/check.py
~~~

This command regenerates the inputs, rebuilds the dependencies, audits 199 statements and replays 381 declarations across three new modules. During development the recorded run reused the root module from the independent [root rebuild](../cutstep/records/replay.log). The command above also builds that module from scratch. Allow 48 GiB of memory.
