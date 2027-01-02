# Height and area of positive density after a zero

[Lean statement](CrownTotal.lean) · [Audit](../../verification/lean438/CrownTotal.log) · [Kernel replay](../../verification/lean438/CrownTotalReplay.log) · [Independent integer tests](../../verification/lean438/CrownTotalExact.log)

Suppose $0\le p\le 1/2$ and $e(p)=0$. Then

$$
\sup_{p\le x\le 1/2} e(x)\le 1.3129711\times10^{-6},
\qquad
\int_p^{1/2} e(x)\,dx\le 1.0608041438\times10^{-9}.
$$

The theorem applies to the first zero, whose existence follows from [Hundred](../hundred/README.md). In particular, it bounds the total area of all positive components to its right, even if there are infinitely many. Whether any such components exist remains open.

The [profile](CrownRecords.lean) gives smaller upper bounds farther to the right.

| Interval | Strict upper bound for $e$ |
|---|---:|
| $[0.464,1/2]$ | $2\times10^{-9}$ |
| $[0.467,1/2]$ | $6.8\times10^{-10}$ |
| $[0.47,1/2]$ | $4.33\times10^{-10}$ |

## From finitely many trials to a continuum

The [lower bound](../rise/README.md) gives $p>0.460135$. If $p\le 0.46088063$, the [quadratic estimate at a zero](CrownTile.lean) controls the first piece by $(x-0.460135)^2/(2\cdot0.460135^2)$. If $p$ is larger we may discard the part of the cover before $p$, since the density is nonnegative.

There are 446 intervals between $0.46088063$ and $0.476191$. Each has two endpoint trials with common transition matrices. This common choice is essential. After scaling, the residual depends affinely on the coupling, so [interpolating the residual](CrownMix.lean) supplies a single quadratic upper bound $1/2+a x+b x^2$ throughout the interval. The proof checks $b\ge0$, uses the larger endpoint value to bound the height and integrates the polynomial exactly. The remaining interval lies in the proved zero set beginning at $10/21$.

The four data files store the endpoint pairs. The independent arithmetic check performs 3,392,000 integer entry tests. Lean generates and verifies the bounds directly from the data and combines them using [CrownClose](CrownClose.lean) and [CrownRecords](CrownRecords.lean).

The independent replay verified 14,656 declarations across 88 modules. The remaining 0 entries are compiler-generated recursion helpers. The axiom audit passed for all 15 statements.

## Reproduction

From the repository root with the [trial](../trial/README.md), [hundred](../hundred/README.md) and [rise](../rise/README.md) dependencies built in their default locations, run

~~~sh
nice -n 10 python3 -B extensions/crown/verify.py
nice -n 10 lake env python3 -B extensions/crown/check.py --jobs 1
nice -n 10 lake env python3 -B extensions/crown/replay.py --jobs 1
~~~
