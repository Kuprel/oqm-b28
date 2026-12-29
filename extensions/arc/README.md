# Zero density on $[250/521,1/2]$

[Lean theorem](ArcBracket.lean) · [Axiom audit](../../verification/lean438/ArcBracket.log) · [Independent integer check](../../verification/lean438/ArcBracketExact.log) · [Kernel replay](../../verification/lean438/ArcBracketReplay.log)

The [previous bound at the endpoint](../front/README.md) extends to a closed interval.
With $\varepsilon=1/\alpha-2$, the uniform estimate is

$$
D_n(\varepsilon)^2\succeq I/7000
\quad(0.078\le\varepsilon\le0.084,\ n\ge0).
$$

The [earlier interval proof](../band/README.md) puts the limiting smallest positive determinant root at or above $0.078$. Each finite smallest root is strictly larger. The estimate above excludes the whole interval through $0.084$, so the limit is at least $0.084$. The [limiting-root theorem](../../Kitaev/Cut/Roots.lean) gives zero density throughout $[250/521,1/2]$.

## Interpolation

The [energy proof](ArcEnergy.lean) joins four certificates at $0.078$, $0.080$, $0.082$ and $0.084$. Each uses 64 levels and an 18-dimensional word space. The last certificate comes from the [endpoint calculation](../front/W084.json.gz). For neighboring nodes $a$ and $b$, writing $\varepsilon=(1-t)a+tb$ gives

$$
(1-t)a^2+tb^2-\varepsilon^2=t(1-t)(a-b)^2.
$$

The [rational tests](ArcMix.lean) bound the error from this term throughout each segment. They check the inequalities for the same cut weights and tables used at $0.084$. The [two noise bounds](ArcNoise.lean) use only the certificates at $0.078$ and $0.084$.

The independent calculation checks $4\cdot584+4\cdot206=3160$ matrix tests. It also checks 801 norms, 10,322 pairs of counts, 160,200 initial bounds and all 20 doublings. After the tail deduction the final bound is $25/131072>1/7000$.

## Reproduce the checks

Complete the [band](../band/README.md#reproduce-the-checks) and [endpoint](../front/README.md#reproduce-the-checks) checks first. From the B28 directory run

~~~sh
python3 -B extensions/arc/verify.py --jobs 1
lake env python3 -B extensions/arc/check.py --jobs 2 --resume
lake env bash -ec '
  export LEAN_PATH=.lake/arc/out:.lake/front/out:.lake/band/out:.lake/credit/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  export LEAN_NAT_MAX_SIZE=268435456
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/arc/modules.txt
'
~~~
