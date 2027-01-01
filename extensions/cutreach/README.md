# A unique positive root on 26 cut sites

[Root and derivative](CutReachResult.lean) · [Enclosure](CutReachN25.lean) · [Axiom audit](CutReachAudit.lean) · [Kernel replay](records/replay.log)

Lean proves that $\det D_t=0$ has exactly one positive real solution for $n=25$ free bits. Every positive unit kernel vector $u$ there has $u^\top G u>0$. The enclosure is

$$
|2^{96}t-19523121687502535549260316519| < 262144.
$$

The center is approximately $0.2464164391542905$ and the radius is $2^{-78}<3.309\times10^{-24}$. The earlier [proof through 25 cut sites](../cutmore/CutMoreResult.lean) and this one cover every cut of size at most 26. This checker treats the new size independently. The [single-transition criterion](../cutbarrier/CutBarrierRoot.lean) still needs an unbounded sequence of sizes.

## Reproduction

Run from the B28 directory with the pinned Lean toolchain, Python 3.12, NumPy 2, SciPy and a C++17 compiler supporting signed 128-bit integers.

~~~sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/cutreach/check.py
~~~

The [checker](check.py) builds the prerequisites, generates the data, audits 2,054 statements and replays 4108 declarations in two new Lean modules. For the full run, allow 50 GiB of memory and 15 GiB of temporary space on a filesystem that permits loading a shared library. Set `TMPDIR` before the second command to use a different temporary directory.

The [generator](prepare.py) calls the [matrix-free solver](../cutmore/speed.py) and its [C++ kernel](../cutmore/kernel.cpp) to propose three vectors. It fixes the center, radius and slope bound $2\times 10^{28}$, keeps $w,y$ and rescales $z$ by the ceiling of the ratio of the target radius to the proposed radius. Each vector has 33,554,432 integer coordinates. Their combined payload is 1.5 GiB. The procedure regenerates them locally and checks the [integer inequalities](../cutdata/verify.py). Results of the floating-point proposal may vary by machine.

The [Lean reader](../cutgrid/CutBlocksData.lean) supplies the exact integer literals. Lean checks 2,048 blocks of 16,384 entries, including all interactions between blocks, then applies the [general block theorem](../cutblocks/CutBlocksRoot.lean). The extra [local sign computation](../cutlocal/signs.py) in the replay record is a separate integer test. Its output is independent of the Lean proof of uniqueness.
