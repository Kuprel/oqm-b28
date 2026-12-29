# Zero density on the interval from 500/1039 to 1/2

[Two-page note](../credit/credit.pdf) · [Lean theorem](BandBracket.lean) · [Lean audit](../../verification/lean438/BandBracket.log) · [Exact arithmetic](../../verification/lean438/BandBracketExact.log) · [Kernel replay](../../verification/lean438/BandBracketReplay.log)

The [cut proof at the endpoint](../credit/README.md) proves
$D_n(0.078)^2\succeq I/200$. Here we get a common bound at every
intermediate parameter, for every chain length. Namely,

$$
D_n(\varepsilon)^2\succeq I/500\qquad
(0.071\le\varepsilon\le0.078,\ n\ge0).
$$

The [previous interval](../lift/README.md) already excludes positive
roots through $0.07106$. The limiting first determinant root is therefore
at least $0.078$. The [root interval theorem](../../Kitaev/Cut/Roots.lean)
gives $e(\alpha)=0$ throughout $[500/1039,1/2]$. For the first zero $p$,
the combined result is

$$
0.4601+2\cdot10^{-28}<p\le 500/1039<0.481232,
\qquad \sup_{p\le\alpha\le1/2}e(\alpha)<0.000252 .
$$

The proof allows further transitions between $p$ and $500/1039$.

## Interpolation

| Estimate | Left and right parameters | Additional data |
| --- | --- | --- |
| Energy | 0.071 and 0.074 | [W071](W071.json.gz) and [W074](W074.json.gz) |
| Energy | 0.074 and 0.078 | W074 and [W078](../credit/W078.json.gz) |
| Ordinary noise | 0.070 and 0.078 | [N070](../depth/N070.json.gz) and [N078](../credit/N078.json.gz) |
| Corrected noise | 0.071 and 0.078 | [N071Plus](N071Plus.json.gz) and [N078Plus](../credit/N078Plus.json.gz) |

[BandMix](BandMix.lean) uses a common profile for the two energy
intervals. It keeps the energy at the upper node and takes
$w_1=37/200$, $w_2=67/2000$, $d=689/7990000$. The ordinary and
corrected noise bounds keep their endpoint constants. The witnesses
are mixed before applying the block estimates. For a mixing fraction
$t$, a quadratic loss $Lt(1-t)$ is covered by endpoint margins $A,B$
if $A,B\ge0$ and

$$
L\le A+B\quad\text{or}\quad(L-A-B)^2\le4AB.
$$

Indeed, after subtracting the loss the remaining expression is
$A(1-t)^2+B t^2+(A+B-L)t(1-t)$. The diagonal correction is affine
in the parameter, as proved in [BandExtra](BandExtra.lean).
[BandNodes](BandNodes.lean) checks the rational hypotheses for the
four pairs of nodes.

We reuse the 801 weight vectors and the 20 choices of centers and
widths from [the endpoint calculation](../credit/settings.py).
The weaker profile changes the first table and all subsequent tables.
The final margin after the tail deduction is

$$
353/131072-1/2048=289/131072>1/500.
$$

The parameter range, short lengths and the conversion from the
charge bound to zero density are part of the Lean check.

## Reproduce the checks

From the B28 directory after the [endpoint proof](../credit/README.md#reproduce-the-checks)
run the following commands.

```sh
python3 -B extensions/band/verify.py --jobs 2
python3 -B extensions/band/rebuild.py
lake env python3 -B extensions/band/check.py --jobs 4 --resume
```

The independent checker tests all seven input matrices by blocks,
including the four reused files. The build uses the existing Lean
proofs for those four files. To replay the declarations introduced here,
use the same build directories.

```sh
lake env bash -ec '
export LEAN_PATH=.lake/band/out:.lake/credit/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
while read -r module
do
    lean --run checks/Replay.lean --module "$module"
done < .lake/band/modules.txt'
```
