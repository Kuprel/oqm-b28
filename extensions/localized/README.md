# Zero density on $[500/1047,1/2]$

[Lean theorem](LocalizedBracket.lean) · [Axiom audit](../../verification/lean438/LocalizedBracket.log) · [Independent exact check](../../verification/lean438/LocalizedBracketExact.log) · [Kernel replay](../../verification/lean438/LocalizedBracketReplay.log)

For every number $n$ of free bits,

$$
D_n(\varepsilon)^2\succeq\frac1{7000}I
\qquad\left(\frac{23}{250}\le\varepsilon\le\frac{47}{500}\right).
$$

The [preceding bound](../field/README.md) puts every finite first positive root strictly above $23/250$. The displayed inequality excludes roots through $47/500$. Thus their limit is at least $47/500$. The [limiting-root theorem](../../Kitaev/Cut/Roots.lean) gives zero density from $1/(2+47/500)=500/1047$ through $1/2$. In particular, the first zero satisfies

$$
0.4601+2\cdot10^{-28}<p\le\frac{500}{1047}<0.477555.
$$

## How the cost of a flip depends on the counts

At each doubling, two weights determine how to combine the estimates from neighboring blocks. The squared change of the weights under a single flip costs energy. The cost depends on *where* the counts of empty runs lie.

Write $i,o$ for the two centered counts and $m=(i+o)/2$. Their contribution to the decision is $i-\max(m,0)$. A flip changes at most one count. On the negative side of $m=0$ the decision is independent of $o$. On the positive side a change in either count enters with a factor of $1/2$. Only flips that might cross the corner need both worst-case factors.

Let $A$ bound the change in $m$ and let $D>0$. With $r(z)=\max(0,\min(1,(z-A)/D))$, the [local estimate](ZoneSlope.lean) uses factors

$$
f(m)=1-\tfrac12r(m),\qquad g(m)=\tfrac12(1-r(-m)).
$$

For a flip from $(i,o)$ to $(i',o')$ the squared change is at most

$$
f(m)f(m')(i-i')^2 + g(m)g(m')(o-o')^2.
$$

The [weighted noise estimate](ZoneNoise.lean) accounts for the change of $f$ and $g$ themselves. The [rational curve](ZoneCurve.lean) used for the two weights has squared chord at most $0.6226(u-v)^2$ between parameters $u,v$. The [integer bounds](ZoneCost.lean) round each cost up separately for each pair of counts, at each scale.

## Exact checks

The [energy interpolation](LocalizedMix.lean) uses the [parameters](settings.py)

$$
(E,d,w_1,w_2)=
\left(\frac{493}{1250},\frac{91167}{2\cdot10^9},
\frac{1524177}{10^7},-\frac{104081}{5\cdot10^7}\right).
$$

The independent check covers 2,404 matrices, the four interpolations and the integer bounds for all 20 doublings. The last table gives $94/131072$. All larger scales together cost at most $1/2048$, leaving $15/65536>1/7000$. The [direct estimates](LocalizedHeld.lean) also cover short chains.

## Reproduce the checks

Complete the [previous checks](../field/README.md#reproduce-the-checks) first. Run from the B28 directory.

~~~sh
nice -n 19 python3 -B extensions/localized/verify.py --jobs 1
nice -n 19 python3 -B extensions/localized/rebuild.py
nice -n 19 lake env python3 -B extensions/localized/check.py --jobs 2 --resume
nice -n 19 lake env bash -ec '
  export LEAN_PATH=.lake/localized/out:.lake/field/out:.lake/peak/out:.lake/arc/out:.lake/front/out:.lake/band/out:.lake/credit/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  export LEAN_NAT_MAX_SIZE=268435456
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/localized/modules.txt
'
~~~
