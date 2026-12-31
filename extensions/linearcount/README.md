# A positive fraction of failing coefficients

[Integer test](LinearCountReturn.lean) · [Localization](LinearCountRange.lean) · [Integral argument](LinearCountTotal.lean) · [Replay](records/replay.log)

Suppose the periodic energy density becomes positive again after its first zero. At a cut with $n$ free bits, use the [walk counts](../accum/README.md) $A_i,B_i,Z_i$ from pairs of walks of length $k$ each with $i$ marks in total. Here $Z_i$ counts the pairs, and $A_i,B_i$ count ways to distinguish a forward mark on the singleton and empty walk respectively.

Fix any integer $m\ge0$. Put $d=m\lfloor\log_2(n+1)\rfloor$, and let $L$ count the indices $0\le i\le2k$ satisfying

$$
 98(2k)<1049i,\qquad 50000i<7973(2k),\qquad B_i>A_i+dZ_i.
$$

[LinearCount.integer](LinearCountReturn.lean) proves that for every sufficiently large $n$ there is a fixed integer $B>0$ such that for every sufficiently large $k$,

$$
 k\le B L.
$$

Both $B$ and the length threshold can depend on $n,m$. [LinearCount.necessary](LinearCountRange.lean) gives the same conclusion in every neighborhood of one common mark fraction $q\in(98/1049,7973/50000)$, with cut threshold and constants allowed to depend on the neighborhood.

The resulting [single-transition criterion](LinearCountReturn.lean) permits a sublinear number of exceptions. For some fixed $m$ and arbitrarily large $n$, it would suffice to show that for every $B$ there are arbitrarily large $k$ with $BL<k$. That unbounded comparison remains open.

## Proof

For positive weight $t$ write $\lambda(t)$ for the leading eigenvalue of the walk matrix and set

$$
 f_i(t)=\frac{|B_i-A_i|\,t^i}{\lambda(t)^{2k}}.
$$

1. On an interval supplied by [excess growth](../crowding/CrowdingWindows.lean), the normalized surplus $(B(t)-A(t)-dZ(t))/\lambda(t)^{2k}$ is eventually bounded below by a positive constant at each point. The [Fourier estimate](../pairdecay/README.md) bounds $f_i(t)$ by a multiple of $1/\sqrt{k}$. A [Baire argument](LinearCountWindow.lean) selects a smaller closed interval of positive length where the surplus is at least $1/M$ and all $f_i(t)\le M/\sqrt{k}$, with one $M>0$ for all large $k$.
2. Terms with $B_i\le A_i+dZ_i$ contribute no positive surplus. By [localization](../cluster/ClusterWindow.lean) each term outside the range contributes at most $1/[k(2k+1)]$ after normalization. Thus for $k\ge2M$, the [sum of the remaining shares](LinearCountMass.lean) is at least $1/(2M)$ throughout the interval.
3. Choose $0<r<s$ with $[r^2,s^2]$ inside this interval. Maximize $f_i(y^2)$ over $r\le y\le s$ at $y_i$. The [strict curvature inequality](../crowding/CrowdingCurvature.lean) yields a constant $c>0$ such that
$$
 f_i(x^2)f_i(y_i^2)(1+c(x-y_i)^2)^{2k}
 \le f_i(xy_i)^2\le f_i(y_i^2)^2 .
$$
   [Canceling the peak](LinearCountPeak.lean) when positive and using Bernoulli's inequality gives
$$
 f_i(x^2)\le\frac{M}{\sqrt{k}}\frac{1}{1+ck(x-y_i)^2}.
$$
4. Each such envelope has integral at most $M\pi/(k\sqrt c)$. [Integrate the sum](LinearCountTotal.lean) on $[r,s]$ to obtain
$$
 \frac{s-r}{2M}\le L\,\frac{M\pi}{k\sqrt c}.
$$
   Rounding the resulting constant upward proves the integer bound.

## Verification

The [audit](LinearCountAudit.lean) covers 24 theorems. The [kernel replay](records/replay.log) checks 1336 declarations across 155 modules against the previously verified libraries. Follow the [synthesis guide](../synthesis/README.md) through the zero interval at $0.098$ using the pinned Lean version. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/linearcount/check.py
~~~

The checker accepts `--lake` for a different directory containing the prerequisite outputs.
