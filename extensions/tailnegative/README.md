# Fixing a tail reverses the sign of a partial average

[Theorem](TailNegativeResult.lean) · [Precise statement](TailNegativeBoth.lean) · [Integer tests](TailNegativeCase.lean) · [Axiom audit](TailNegativeAudit.lean) · [Kernel replay](records/replay.log)

The [reflection formula](../frontmirror/README.md) makes the signs of partial averages relevant to the single-transition problem. Requiring positivity separately for every fixed tail is too strong. On 23 sites Lean proves opposite signs for the same partial charge, at the same root and for the same vector.

## The example

Use the [cut on 22 free bits](../cutplus/README.md), its unique positive determinant root $t$ and a positive unit vector $u$ with $D_t u=0$. Let $A_3$ include the first four terms, starting at site zero. Write $S$ for the sixteen configurations with bit 4 set, bits 5 through 21 clear, and the first four bits arbitrary. In the integer order with bit zero least significant, $S$ runs from 16 to 31. Then

$$
u^\top A_3 u>0,\qquad
1000\sum_{x\in S}u_x (A_3 u)_x < -\sum_{x\in S}u_x^2.
$$

Only the first four bits can change under $A_3$. Thus fixing the specified tail gives a conditional average strictly below $-1/1000$. The [total derivative](TailNegativeCase.lean) is also strictly positive. This example leaves the sign of the unrestricted average at general lengths open.

## How Lean checks the signs

The [interval calculation](TailNegativeBeam.lean) follows the two branches of the partial charge, with integer bounds for the root and each coordinate. [Summing](TailNegativeSum.lean) on the slice and [rescaling](TailNegativeCert.lean) gives the strict negative sign.

For the full average, write $u=(v,w)$ according to the first bit and put $b(u)=u^\top T u$ for the first flip. The [recursion](TailNegativeMean.lean) for $a_i(u)=u^\top A_i u$ is

$$
a_0(u)=t b(u),\qquad
a_{i+1}(u)=t b(u)+a_i(v)-a_i(w)-2b(w).
$$

This uses 15 first-flip averages through depth three. The [integer samples](TailNegativeSamples.lean) are checked by packed multiplication. The [interval proof](TailNegativeTree.lean) includes the rounding errors and the error in the proposed vector, then combines the bounds using this recursion. The full sum includes all 4,194,304 coordinates.

## Reproduction

With the base library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/tailnegative/check.py
~~~

The checker regenerates the 22-bit inputs, rebuilds the dependencies, audits 53 statements and replays 163 declarations across ten modules. Allow 40 GiB of memory.
