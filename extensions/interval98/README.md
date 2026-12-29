# Zero density from $500/1049$ through $1/2$

[Lean theorem](Interval98Bracket.lean) · [Independent checker](verify.py) · [Integer tables](rebuild.py) · [Axiom audit](../../verification/lean438/Interval98Bracket.log) · [Exact verification](../../verification/lean438/Interval98BracketExact.log) · [Kernel replay](../../verification/lean438/Interval98BracketReplay.log)

For every number $n$ of free bits,
$$
D_n(\varepsilon)^2\succeq I/7000
\qquad (12/125\le\varepsilon\le49/500).
$$

The [preceding interval](../twin/README.md) puts the first positive determinant root strictly above $12/125$ at every finite size. The new estimate excludes all roots up to $49/500$ from there. Thus the limiting first root is at least $49/500$. By the [limiting-root theorem](../../Kitaev/Cut/Roots.lean) the energy density vanishes throughout $[500/1049,1/2]$.

## What changes at the cut

The [two-bit correction](../twin/README.md#two-improvements-at-a-cut) and the skew-symmetric right boundary estimate apply again. The new [interpolation](Interval98Nodes.lean) reuses three certificates at $12/125$ and replaces the fourth with [a new matrix certificate](G096Wide.json.gz). This allows a common coefficient of 24 on the energy in the squared-count estimate at both endpoints. The [energy and flip estimates](Interval98Mix.lean) and the [additional flip estimate](Interval98Extra.lean) hold between the endpoints. The [common parameters](settings.py) are
$$
(E,d,w_1,w_2)=
\left(\frac{3709}{10000},\frac{66929}{1250000000},
\frac{7224509}{50000000},-\frac{1344541}{50000000}\right).
$$

At each endpoint the checker verifies 584 energy matrices and three groups of 206 matrices for the costs of flips. The initial table uses 801 norms, 10,322 pairs of counts and 160,200 inequalities. The [iteration](Interval98Final.lean) uses the [local variation bound](../localized/README.md#how-the-cost-of-a-flip-depends-on-the-counts) over 20 doublings. After subtracting the estimate for all later costs the lower bound for long chains is
$$
\frac{243}{131072}-\frac{1}{2048}=\frac{179}{131072}>\frac1{7000}.
$$

## Reproduce the checks

Complete the [preceding checks](../twin/README.md#reproduce-the-checks) first. Run from the B28 directory.

~~~sh
nice -n 19 python3 -B extensions/interval98/verify.py --jobs 1
nice -n 19 python3 -B extensions/interval98/rebuild.py
nice -n 19 lake env python3 -B extensions/interval98/check.py --jobs 2 --resume
nice -n 19 lake env bash -ec '
  export LEAN_PATH=.lake/interval98/out:.lake/twin/out:.lake/localized/out:.lake/field/out:.lake/peak/out:.lake/arc/out:.lake/front/out:.lake/band/out:.lake/credit/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  export LEAN_NAT_MAX_SIZE=268435456
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/interval98/modules.txt
'
~~~
