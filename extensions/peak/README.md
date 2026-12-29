# Zero density on $[100/209,1/2]$

[Lean theorem](PeakBracket.lean) · [Axiom audit](../../verification/lean438/PeakBracket.log) · [Independent exact check](../../verification/lean438/PeakBracketExact.log) · [Kernel replay](../../verification/lean438/PeakBracketReplay.log)

For every number $n$ of free bits the signed charge satisfies

$$
D_n(\varepsilon)^2\succeq \frac1{7000}I
\qquad\left(\frac{21}{250}\le\varepsilon\le\frac9{100}\right).
$$

The [previous interval](../arc/README.md) puts the limiting first determinant root at or above $21/250$. Every finite first root is strictly larger than this limit. The estimate excludes the remaining segment up to $9/100$, so the limit is at least $9/100$. Substituting $\alpha=1/(2+\varepsilon)$ into the [limiting-root theorem](../../Kitaev/Cut/Roots.lean) gives zero energy density on the full interval $[100/209,1/2]$.

In particular, the first zero satisfies

$$
0.4601+2\cdot 10^{-28}<p\le \frac{100}{209}<0.478469.
$$



## Counting the runs changed by one flip

A block has 800 possible starts for a run of 12 zeros. Let $\Delta$ count the indicators that change when a flip acts on bits $k,k+1$. In general $\Delta\le13$. If bit $k-1$ is occupied, every run containing it fails the test both before and after the flip. Only starts at $k$ and $k+1$ can contribute, giving $\Delta\le2$.

This matters most where the flip coefficient is large. Put $L=1-2x_{k-1}$ and define

$$
s=\frac{4-11\varepsilon}{26},\qquad g'=1+\frac{\varepsilon}{s}.
$$

The [counting lemma](GateCount.lean) gives

$$
(1+\varepsilon-L)\Delta^2\le 13s(g'-L)\Delta.
$$

The new coefficient $s(g'-L)$ is $\varepsilon$ for an empty preceding bit and $2(2+\varepsilon)/13$ for an occupied one. This lets the [estimate for doubling](GateNoise.lean) use a separate pair of [left](G084.json.gz) and [right](G090.json.gz) endpoint certificates. The estimates at the initial scale still use both [ordinary](N090.json.gz) and [corrected](N090Plus.json.gz) flip costs.

## Sharing one table across the interval

The [energy estimates](PeakMix.lean) interpolate the [two](W084Plus.json.gz) [endpoint certificates](W090.json.gz) with the quadratic error included. The initial table uses the [cut weights](../credit/README.md#paying-for-a-flip) and the rational bounds

$$
(E,d,w_1,w_2)=
\left(\frac{437}{1000},\frac{7559}{200000000},
\frac{15530249}{100000000},\frac{1969}{125000}\right).
$$

At a smaller $\varepsilon$, let $r=\frac{68}{25}(9/100-\varepsilon)$. The proof allows $w_2$ to increase by $r$ and reduces the coefficient of the count $m$ in both flip costs by $r$. In the [initial inequality](PeakPairs.lean) the net change is

$$
m r \left(g_m^2+t_m^2-u_m^2\right)\ge0.
$$

The same 801 sets of weights therefore work throughout the interval. The [rational input](settings.py) determines all rounding and the choices at each doubling.

The independent calculation checks $2(584+3\cdot206)=2404$ matrices, all four interpolations, 801 norms, 10,322 count pairs and 160,200 initial bounds. It rebuilds 1,640,000 entries covering the initial table and the 20 doublings. The last table gives $145/131072$. All remaining scales together cost at most $1/2048$, leaving $81/131072>1/7000$. Separate matrix bounds cover the short chains.

## Reproduce the checks

Complete the [arc checks](../arc/README.md#reproduce-the-checks) first. Run from the B28 directory.

~~~sh
nice -n 19 python3 -B extensions/peak/verify.py --jobs 1
nice -n 19 python3 -B extensions/peak/rebuild.py
nice -n 19 lake env python3 -B extensions/peak/check.py --jobs 2 --resume
nice -n 19 lake env bash -ec '
  export LEAN_PATH=.lake/peak/out:.lake/arc/out:.lake/front/out:.lake/band/out:.lake/credit/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  export LEAN_NAT_MAX_SIZE=268435456
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/peak/modules.txt
'
~~~
