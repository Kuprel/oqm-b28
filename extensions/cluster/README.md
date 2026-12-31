# Many violations near one mark fraction

[Fixed range](ClusterReturn.lean) · [Arbitrary neighborhoods](ClusterCount.lean) · [Tail bound](ClusterWindow.lean) · [Replay](records/replay.log)

Suppose the periodic energy density becomes positive again after its first zero. At each cut with $n$ free bits consider the [pairs of walks](../accum/README.md) of length $k$ each. For pairs with exactly $i$ marks write $Z_i$ for the count, and $A_i,B_i$ for the counts with a distinguished forward mark on the singleton walk and the empty walk respectively. Fix an integer $m\ge0$ and put $d=m\lfloor\log_2(n+1)\rfloor$.

## An integer test

Count just the indices satisfying **all three** inequalities

$$
 98(2k)<1049i,\qquad 50000i<7973(2k),\qquad B_i>A_i+d Z_i.
$$

Call this count $L$. [Cluster.integer](ClusterReturn.lean) shows that for every sufficiently large cut there is a fixed positive integer $B$ such that for every sufficiently large $k$,

$$
 k\le B\, L^2(1+\lfloor\log_2 k\rfloor).
$$

Thus the [lower bound on the number of distinct violations](../crowding/README.md) still holds when counting only mark fractions between about 9.34223% and 15.946%. Both $B$ and the length threshold can depend on the cut.

[Cluster.single](ClusterReturn.lean) gives a sufficient condition for a single transition. For some $m$ and arbitrarily large $n$, show that for every $B$ there are arbitrarily large $k$ with $BL^2(1+\lfloor\log_2 k\rfloor)<k$. The required unbounded comparison remains open.

## A common center

[Cluster.necessary](ClusterCount.lean) proves a stronger conclusion. There is one $r$ with zero bulk energy and

$$
 98/1049 < q=\frac{2r}{2+r}<7973/50000
$$

such that for **every** $a<q<b$ and every $m$, the same lower bound on $L$ holds with the first two inequalities replaced by $a(2k)<i<b(2k)$. Here $r=1/\alpha-2$, so $q=2-4\alpha$. The cut threshold can depend on $a,b,m$. The [local test](ClusterReturn.lean) allows a different neighborhood for each candidate $q$.

## Why the same indices can be counted inside the range

Let $W(t)$ be the walk matrix with mark weight $t$, and $\lambda_n(t)$ its leading eigenvalue. For either endpoint $c=a,b$ use the [derivative of the limiting profile](../zoom/ZoomSlope.lean) to choose $h<0$ on the left and $h>0$ on the right with

$$
 e^{-ch}(2+r e^h)^2<(2+r)^2.
$$

Choose $x<1$ positive and close enough to one that both inequalities still hold with $x(2+r)^2$ on the right. At $r$ the signed ground value has absolute value at most two by the [finite boundary estimate](../cascade/CascadeHeight.lean). The [supporting line](../crowding/CrowdingSupport.lean) for $\lambda_n$ has nonnegative constant term. Thus for $w=xr$ and both tilts, [eventually in the cut size](ClusterTilt.lean),

$$
 e^{-ch}\lambda_n(r e^h)< x\big[n(2+r)^2-4\big] \ \le\ \lambda_n(w).
$$

At each fixed tilted weight $z=r e^h$ one has $B_i z^i\le k Z(z)\le k^2\lambda_n(z)^{2k}$ for all sufficiently large $k$. For $w\le t\le r$ and an index beyond the corresponding endpoint, $(i-2kc)h\ge0$ gives

$$
 B_i t^i\le B_i r^i\le k^2\big[e^{-ch}\lambda_n(r e^h)\big]^{2k}.
$$

After multiplying by $k(2k+1)$ this is [strictly below](ClusterDecay.lean) $\lambda_n(w)^{2k}$ for every sufficiently large length. It is therefore too small to be a [heavy term](../crowding/CrowdingHeavy.lean) at any such $t$. The [interval argument](../crowding/CrowdingWindows.lean) applies above the fixed $w$, so the [counting proof](ClusterCount.lean) now uses only indices inside the desired range.

## Verification

The [audit](ClusterAudit.lean) covers 19 new theorems. The [kernel replay](records/replay.log) checks 1186 declarations across 133 modules against the previously verified libraries. Follow the [synthesis guide](../synthesis/README.md) through the zero interval at $0.098$ using the pinned Lean version. The prerequisites are the base, floor, rise, and count through interval98 modules. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/cluster/check.py
~~~

Use `--lake` for an alternate directory containing the prerequisite outputs.
