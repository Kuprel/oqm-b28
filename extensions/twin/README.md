# Zero density from $125/262$ through $1/2$

[Lean theorem](TwinBracket.lean) · [Axiom audit](../../verification/lean438/TwinBracket.log) · [Exact verification](../../verification/lean438/TwinBracketExact.log) · [Independent checker](verify.py) · [Integer tables](rebuild.py) · [Kernel replay](../../verification/lean438/TwinBracketReplay.log)

For every number $n$ of free bits,
$$
D_n(\varepsilon)^2\succeq I/7000
\qquad (47/500\le\varepsilon\le12/125).
$$

The [preceding estimate](../localized/README.md) puts the first positive determinant root above $47/500$ at every size. The new interval excludes all roots through $12/125$. Their limiting first root is therefore at least $12/125$. By the [limiting-root theorem](../../Kitaev/Cut/Roots.lean), the density is zero on $[1/(2+12/125),1/2]$. The first zero $p$ satisfies

$$
0.4601+2\cdot10^{-28}<p\le125/262<0.47709924.
$$

## Two improvements at a cut

An empty run lets us split a chain into two shorter pieces. The energy estimate uses the bits just before the run in two ways.

* [Two-bit correction](DualCut.lean). The left piece can retain a matrix acting on the last two bits. The [remaining quadratic form](DualReward.lean) depends also on the preceding bit. Its entries are affine in the coupling for a fixed correction. The [window calculation](DualRead.lean) reads this form from four rows for the two-bit words. The [flip estimate](DualCharge.lean) applies the correction when a flip can change the count of empty runs.
* [Right boundary estimate](SweepWindow.lean). A skew-symmetric matrix supplies a lower bound for the part of the energy beyond the window. Convex combinations preserve this inequality. The [two linear pieces](SweepRamp.lean) can therefore use separate choices at each of the three interpolation nodes. [Short chains](SweepPairs.lean) use a direct estimate.

## Exact checks

The [common energy estimate](TwinMix.lean) uses the [rational parameters](settings.py)

$$
(E,d,w_1,w_2)=
\left(\frac{3883}{10000},\frac{471557}{10^{10}},
\frac{59979}{390625},-\frac{760761}{10^8}\right).
$$

At each endpoint the independent checker verifies 584 energy matrices and three groups of 206 matrices for the costs of the flips. Together these give 2,404 matrix tests. The four interpolations cover the entire interval. The count estimates use 801 norms, 10,322 pairs of counts and 160,200 inequalities for the initial table.

The [local variation bound](../localized/README.md#how-the-cost-of-a-flip-depends-on-the-counts) applies at all 20 doublings. The last table gives $624/131072$. The sum of the costs at all later levels is at most $1/2048$. The difference is $35/8192>1/7000$.

## Reproduce the checks

Complete the [previous checks](../localized/README.md#reproduce-the-checks) first. Run from the B28 directory.

~~~sh
nice -n 19 python3 -B extensions/twin/verify.py --jobs 1
nice -n 19 python3 -B extensions/twin/rebuild.py
nice -n 19 lake env python3 -B extensions/twin/check.py --jobs 2 --resume
nice -n 19 lake env bash -ec '
  export LEAN_PATH=.lake/twin/out:.lake/localized/out:.lake/field/out:.lake/peak/out:.lake/arc/out:.lake/front/out:.lake/band/out:.lake/credit/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  export LEAN_NAT_MAX_SIZE=268435456
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/twin/modules.txt
'
~~~
