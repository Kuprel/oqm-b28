# Finite estimates at 0.47

[One-page note](finite.pdf) · [Typst source](finite.typ) · [Lean proof](Finite047.lean) · [Lean audit](../../verification/lean438/Finite047.log) · [Exact checks](../../verification/lean438/Finite047Exact.log) · [Kernel replay](../../verification/lean438/Finite047Replay.log)

The [longer certificate](../long/README.md) proves the cubic inequality
from 503 to 537 sites. The [eight-bit estimate](../wide/README.md)
extends it through 755 sites and excludes roots through $0.12767$
for up to 772 sites.

Let $N=n+1$ be the number of sites, $D_n(\varepsilon)$ the
[signed charge](../../Kitaev/Cut/Cube.lean) on $n$ free bits and
$a_n$ its first positive determinant root. With $\varepsilon=1/\alpha-2$,
the target $\alpha=0.47$ corresponds to $6/47$.

* For $N\le512$ we prove $a_n>12769/100000>6/47$. This improves the
  [earlier 148-site result](../lift/README.md#what-the-finite-check-at-047-proves).
* For $N\le502$ we prove the stronger estimate
  $D_n(\varepsilon)^2\succeq(\varepsilon^3/16)I$ on
  $[3/25,6383/50000]$. This includes both $\alpha=0.47$ and
  $\alpha=50000/106383=0.469999906\ldots$.

The [cubic criterion](../../Kitaev/Cut/Cubic.lean) needs the second
inequality at every length. At $\varepsilon=6383/50000$ the theorem
`strict_of_tail` reduces the remaining sufficient condition to
$N\ge503$. The [later finite proof](../cut144/README.md) includes 503 sites.
The separate fourth-order estimate at this coupling is proved through
[2,242 sites](../step/README.md).

## Three centers for the root test

The [energy certificate format](../../checks/cut/README.md) gives
the following estimate with a hard right boundary for $N\ge7$.

$$
D_n(a)^2\succeq \big(h-d(N-7)\big) I.
$$

| Certificate | Center $a$ | $h$ | $d$ |
| --- | ---: | ---: | ---: |
| [W072](../depth/W072.json.gz) | $9/125$ | $247781/2^{19}$ | $1643843699/2^{44}$ |
| [W110](W110.json.gz) | $11/100$ | $270928337403/2^{40}$ | $4546022797/2^{44}$ |
| [W120](W120.json.gz) | $3/25$ | $1691037639047/2^{43}$ | $352542019/2^{40}$ |

The two new files optimize the hard boundary estimate directly. In the
shared format the ramp coefficient $E$ is zero and the three sets of
interior matrices coincide. We verify all 584 inequalities per file,
including the unused soft right boundary. None of these centers by
itself gives zero density at its corresponding coupling.

For $a,t>0$ the [difference identity](../interval/RootDistance.lean)
gives $(D_n(t)-D_n(a))^2=N(t-a)^2 I$. Applying the estimate at $a$ to
a kernel vector at $t$ shows that a root requires

$$
h+7d\le N\big((t-a)^2+d\big).
$$

To exclude a whole interval it is enough to contradict this at both
endpoints, since the right side is convex in $t$. First, at 615 sites
W072 excludes $[0.07106,0.098]$ and W110 excludes $[0.098,0.122]$.
The [all-length bound](../lift/LiftInterval.lean) already gives
$a_n>0.07106$, so the first root exceeds $0.122$ through 615 sites by
[monotonicity](../../Kitaev/Cut/Roots.lean). In particular it exceeds
the W120 center $0.120$. W120 now applies from that center up to each
of the endpoints below. Each row gives a sufficient size range.

| $\alpha$ | Proved lower bound on $a_n$ | Sites $N$ |
| --- | --- | ---: |
| $47/100=0.47$ | $a_n>6/47$ | $\le512$ |
| $100000/212769=0.469993279\ldots$ | $a_n>12769/100000$ | $\le512$ |
| $125/266=0.469924812\ldots$ | $a_n>16/125$ | $\le505$ |
| $469/1000=0.469$ | $a_n>62/469$ | $\le414$ |
| $7/15=0.466666\ldots$ | $a_n>1/7$ | $\le230$ |

## The square estimate on the whole interval

Write $A=D_n(3/25)$ and $B=D_n(\varepsilon)$. Expanding the positive
square $(A-16B)^2$ gives

$$
B^2\succeq\frac{A^2}{16}-\frac{(A-B)^2}{15}
\succeq\left(\frac{h-d(N-7)}{16}-
\frac{N(\varepsilon-3/25)^2}{15}\right)I.
$$

For $7\le N\le502$ and $3/25\le\varepsilon\le6383/50000$ this is
smallest at the upper endpoint of both ranges. The exact check there is

$$
\frac{2725826739165765961}{20615843020800000000000}
>\frac{260060583887}{2000000000000000}
=\frac{(6383/50000)^3}{16}.
$$

For $N\le6$ the [short-chain bound](../../Kitaev/Cut/Roots.lean)
$(1-\varepsilon)(1-N\varepsilon)$ suffices. At $N=503$ this particular
W120 calculation falls below the required threshold. For $N\ge607$
the W120 estimate $h-d(N-7)$ is negative even at its center. The other
two estimates also have $d>0$, so the three alone cannot give a positive
uniform lower bound at arbitrarily large sizes.

## Reproduce the checks

From the B28 root run the [independent verifier](verify.py) with
Python 3.10 or later. It uses only the standard library.

~~~sh
python3 -B extensions/finite/verify.py --jobs 3
~~~

After the [main build](../../README.md#verify-the-proofs) and the
[three interval extensions](../lift/README.md#reproduce-the-checks),
check the [finite proof](check.py) with Lean 4.38.0-rc2.

~~~sh
export LEAN_NUM_THREADS=1
lake env python3 -B extensions/finite/check.py --jobs 3 --resume
~~~

To repeat the kernel replay from direct imports run

~~~sh
lake env bash -ec '
  export LEAN_PATH="$PWD/.lake/finite/out:$PWD/.lake/lift/out:$PWD/.lake/depth/out:$PWD/.lake/count/out:$PWD/.lake/theorem1/out:$LEAN_PATH"
  while read -r module; do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/finite/modules.txt
'
~~~

To typeset the note use Typst 0.15 with Lato and Libertinus Serif.

~~~sh
typst compile --pdf-standard 1.5 extensions/finite/finite.typ
~~~
