# Reflection and strict inequalities for initial empty sites

[Ground vector](ReflectCutGround.lean) · [Strict bounds](ReflectCutPrefix.lean) · [Audit](ReflectCutAudit.lean) · [Kernel replay](records/replay.log)

This extension proves inequalities for **every** positive cut ground vector, at **every** length and every $t>0$. It supplies an explicit choice of the [reflection](../../Kitaev/Cut/Dual.lean) that exchanges the two ends.

Fix the first $k$ bits at zero. Write $a$ and $b$ for the two vectors obtained by setting the next bit to zero and one, respectively. Write $W_n$ for the reflection on the remaining $n$ bits. [Theorem after_zeros](ReflectCutPrefix.lean) gives all three bounds

$$
\left|(W_n b)_j\right| < (W_n a)_j \quad\text{for every }j,\qquad
\sum_j b_j < \sum_j a_j,\qquad
\sum_j b_j^2 < \sum_j a_j^2 .
$$

The proof does not assume that the charge vanishes. It also gives the [vacuum identity](ReflectCutGround.lean) $u(0^n)=2^{-n/2}\sum_z u(z)$ for a ground vector on $n$ free bits.

## Why the bounds are strict

The [recursive transform](ReflectCutWalsh.lean) starts with $W_0=1$. Split a vector into its branches $(a,b)$ at the **first** bit. Let $J$ duplicate a vector across the **last** bit and let $L$ multiply each component by its parity sign. Then

$$
W_{n+1}(a,b)=2^{-1/2}\bigl(JW_n a + L J W_n b\bigr).
$$

[Orthogonality](ReflectCutWalsh.lean) follows by summing over the last bit. The [intertwining identities](ReflectCutCharge.lean) show that $W$ preserves the signed charge and exchanges the two boundary operators. The ground eigenspace is simple, so the positive unit ground vector maps to itself up to sign. Its transformed vacuum coordinate is positive, fixing the sign.

[The last-bit averages](ReflectCutHalf.lean) now recover $W_n a$ and $W_n b$ from the sum and signed difference of two strictly positive coordinates. This proves strict pointwise domination. Both $a$ and $W_n a$ stay strictly positive, so the argument repeats after fixing an arbitrary number of initial bits at zero. Evaluating at the vacuum gives the sum bound. Orthogonality gives the squared-norm bound.

These inequalities constrain the amplitudes in the [signed-energy identity](../kink/README.md). A full proof of the single transition still needs an estimate controlling the negative contribution in that identity or another sufficient criterion.

## Reproduction

With the base Lean library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/reflectcut/check.py
~~~

The checker rebuilds dependencies, audits 68 statements and replays all 99 declarations in eight modules.
