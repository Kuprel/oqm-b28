# Three vectors suffice to prove uniqueness of a cut root

[Final test](CutBarrierScale.lean) · [Maximum principle](CutBarrierOrder.lean) · [All roots in one interval](CutBarrierWindow.lean) · [Positive cross pairing](CutBarrierRoot.lean) · [Kernel replay](records/replay.log)

For the [signed cut](../../Kitaev/Cut/Cube.lean) on $n$ free bits, let $N=n+1$, $D_t=D_0+tG$, where $G$ is the [direction matrix](../localize/CutDirection.lean), and $H_t=D_t^2$. Write $o$ for the vacuum. All positive roots of $\det D_t$ lie in $(0,1]$. At each such root the kernel contains a strictly positive vector.

**Lean proves a conditional theorem for every size.** The input consists of three vectors of length $2^n$ and five scalars. Six signed matrix-vector products suffice to check it. The test bounds every positive root, proves uniqueness and gives a strictly positive derivative pairing. The remaining question is whether suitable inputs exist at arbitrarily large sizes.

## Test with integer inputs

Choose integers $L,p,h,M,m$ with $0<h\le p$, $p+h\le L$ and $0<m\le M$. Write $B=pG+LD_0$. Supply vectors $w,y,z$. Check $w_o>0$, $z_o=0$ and the following componentwise inequalities.

$$
\begin{aligned}
0\le z\le w\le M,\qquad &N z<m,\\
Gw+D_0 y\ge m,\qquad &Gw+D_1 y\ge m,\\
|B w| &<h m,\\
(B^2 z)_i &>18N^2hLM \quad(i\ne o).
\end{aligned}
$$

[Theorem `Check.result`](CutBarrierScale.lean) proves that there is exactly one positive root $t$ and that

$$
\frac{p-h}{L}<t<\frac{p+h}{L},\qquad u^\top G u>0
$$

for its positive unit kernel vector $u$. The test works for real inputs as well.

## Why the test works

Set $c=p/L$ and $d=h/L$. The first argument uses just $w$ and the correction $y$. Define $q_t=Gw+D_t y$. This vector is affine in $t$, hence $q_t\ge m$ throughout $[0,1]$. If $D_tu=0$ with $u>0$, symmetry gives

$$
0=u^\top D_cw+(t-c)u^\top q_t.
$$

The strict residual inequality gives $|t-c|<d$. In fact [`Window.contains`](CutBarrierWindow.lean) works with the weaker entrywise bounds $|D_cw|<d q_j$ for $j=0,1$. [`single_of_windows`](CutBarrierWindow.lean) shows that these two-vector enclosures alone would suffice for a single transition if the radii tend to zero along an unbounded sequence.

For uniqueness at a single size the third vector $z$ gives **pointwise bounds on the kernel vector**. At any possible root $t$,

$$
(H_t(w-z))_i<0<(H_t(w+z))_i\qquad(i\ne o).
$$

The [row bounds](CutBarrierNorm.lean) give $\|G\|_\infty\le N$ and $\|D_s\|_\infty\le3N$ when $|s|\le1$. The resulting [variation estimate](CutBarrierChange.lean) for $H_s(w\pm z)$ is $12N^2dM$ on the interval, while $\|H_c w\|_\infty\le3N^2dM$. The lower bound on $H_c z$ covers both errors. The Lean proof also allows a [separate test at the two ends](CutBarrierBand.lean) with the quadratic correction from $G^2=NI$.

Rescale $u$ so that $u_o=w_o$. Since $H_tu=0$ and $H_t$ has nonpositive off-diagonal entries, a maximum of $(w-z)_i/u_i$ away from the vacuum would give $(H_t(w-z))_i\ge0$. The same argument for $-(w+z)$ proves $w-z\le u\le w+z$. This is the [comparison lemma](CutBarrierOrder.lean).

For another positive root $s$ with kernel vector $v>0$, we have $Gu+D_s y>0$ because $q_s\ge m$ and $\|G(u-w)\|_\infty<m$. Thus $v^\top G u>0$. Pairing $D_t-D_s$ against $v,u$ forces $t=s$. [`single_of_tests`](CutBarrierRoot.lean) gives the unbounded-size implication without requiring small radii.

## Reproduce the Lean proof

From the B28 directory with the pinned toolchain,

```sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/cutbarrier/check.py
```

The [checker](check.py) audits [30 statements](CutBarrierAudit.lean) and replays 106 declarations in eight modules.
