# Zero density at 250/521

[Lean theorem](FrontBracket.lean) · [Axiom audit](../../verification/lean438/FrontBracket.log) · [Exact arithmetic](../../verification/lean438/FrontBracketExact.log) · [Kernel replay](../../verification/lean438/FrontBracketReplay.log)

Let $p$ be the first zero of the limiting energy density $e$ on
$[0,1/2]$. The all-length estimate and its consequences are

$$
D_n(21/250)^2\succeq I/7000\quad(n\ge0),\qquad
e(250/521)=0,\qquad
0.4601+2\cdot10^{-28}<p\le250/521<0.479847.
$$

The [interpolation proof](../arc/README.md) extends this endpoint
result to the entire interval $[250/521,1/2]$.

## The certificate

The [cut estimate](../credit/README.md) uses the positive contributions
of two bits preceding a run of 12 zeros. Here the [energy data](W084.json.gz)
use a word space of dimension $3^2+2\cdot2^2+1=18$ and 64 levels.
The [matrix checker](RawWide.lean) accepts a variable word dimension
and packing width. The window entries use 72 bits and the compressed
matrices use 88. There are 584 energy tests and 206 tests for each of
the [ordinary](N084.json.gz) and [corrected](N084Plus.json.gz) noise
bounds. All three certificates use $\varepsilon=21/250$.

For the ordinary noise bound, write the affine allowance for $m$ starts
and $k$ hits as $m\nu+k\delta+c$. Blocks have 800 starts separated
from the next block by a gap of 71. Increasing the constant to
$\max(c,71(\nu+\delta))$ covers these gaps when blocks are combined.
The [parameter checks](FrontNode.lean) include this inequality and
the short chains.

The [rational weights](settings.py) were obtained by optimizing the
squared coordinates of the cut vectors, then rounding the coordinates
in units of $2^{-40}$. The independent checker verifies the norms,
all 10,322 pairs of neighboring counts and all 160,200 first-table
bounds. It then reconstructs the [tables](front.json.gz) through
20 doublings. The final lower bound, after deducting the tail, is

$$
89/131072-1/2048=25/131072>1/7000.
$$

The [cubic criterion](../../Kitaev/Cut/Cubic.lean) converts this into
zero density. For any two zeros $a<b$ the density in between is at most
$\frac12((b-a)/(b+a))^2$. With endpoints $p,250/521$ and then
$250/521,50000/103553$, the [combined proof](FrontBracket.lean)
gives $e(\alpha)<10584088641/47963588177282<0.000221$ for every
$\alpha\in[p,1/2]$.

## Reproduce the checks

Run these commands from the B28 directory after the
[credit check](../credit/README.md#reproduce-the-checks).
The two Python checks use exact integer and rational arithmetic.

~~~sh
python3 -B extensions/front/verify.py --jobs 2
python3 -B extensions/front/rebuild.py
lake env python3 -B extensions/front/check.py --jobs 4 --resume
lake env bash -ec '
  export LEAN_PATH=.lake/front/out:.lake/credit/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/front/modules.txt
'
~~~
