# Comparing two couplings by rectangular matrices

[Pairing](ArmMapPair.lean) · [Rank one](ArmMapRank.lean) · [Two couplings](ArmMapLevels.lean) · [Rational entries](ArmMapRational.lean) · [Interval cover](ArmMapCover.lean) · [Obstruction](ArmMapObstruction.lean) · [Equivalences](ArmMapCriterion.lean) · [Replay](records/replay.log)

The question is whether the periodic energy density vanishes everywhere from its first zero $p$ up to $1/2$. These equivalences leave an infinite family of finite problems open.

Write $x=1/\alpha-2$ and $F(x)$ for the density at $\alpha=1/(2+x)$. Write $C_n(a)$ for the [one-pin charge](../splice/README.md) on $n$ free bits and $D_m(b)$ for the ordinary charge on $m$ free bits. Their signed eigenvalues on the positive ground states are $s_n(a)$ and $d_m(b)$.

## Finite comparison

Choose two entrywise nonnegative $2^n\times 2^m$ matrices $Z,W$ with $Z\ne0$. The comparison at cost $K$ is the entrywise inequality

$$
 C_n(a) Z \ \le\ K Z + W D_m(b).
$$

The two sizes and the two matrices may differ. No bound on the entries of $W$ is needed. For $a,b>0$, such matrices exist exactly when

$$
 s_n(a)\le K \quad \text{or}\quad d_m(b)>0.
$$

Indeed, pair with strictly positive eigenvectors $u,v$ on the left and right. This gives

$$
 (s_n(a)-K)u^\top Zv \ \le\ d_m(b)u^\top Wv.
$$

Conversely use $Z=uv^\top$ and $W=cZ$. If $s_n(a)<K$ or $d_m(b)>0$, one can take $c>0$ so that every comparison is strict. Openness then permits rational approximation of both matrices.

## Countable test

Fix any rational $\delta>0$. The single-transition statement is equivalent to the following condition.

* For every rational $a$ in $(0.098,0.174)$ and every $n$, cover $[a,\min(a+\delta,0.174)]$ by a finite list of open intervals with rational endpoints.
* For each interval provide one size $m$ and two strictly positive rational matrices $Z,W$. Verify the strict comparison at cost $1$ for both endpoints $b$, using the same matrices at the two endpoints.

The matrix entries depend affinely on $b$, so the comparisons extend through each interval. The formal statement uses rational data cast to real numbers and set inclusion for coverage. It proves the equivalence without supplying a search algorithm or a list of witnesses for all sizes.

For the forward implication, either $F(a)=0$ and $s_n(a)^2<1/2$ for every $n$, or $F(b)>0$ for every $b$ in the closed interval and $d_m(b)>0$ eventually at each such $b$. Strict comparisons exist pointwise, so compactness gives the finite list.

For the converse, re-entry would give a rational $a$ in this band with $F(a)>0$ followed by a zero at some $a<b<\min(a+\delta,0.174)$. At that $b$, all $d_m(b)$ are negative, while $s_n(a)/\sqrt{n+1}$ tends to a positive limit. The comparison would require $K>c\sqrt{n+1}$ for some $c>0$ at all sufficiently large $n$, uniformly over every choice of $m$.

## A weaker sufficient construction

The theorem `sparse` allows real $b$ strictly inside the interval and requires only that for every $c>0$ there be arbitrarily large $n$ admitting a weak comparison at $K=c\sqrt{n+1}$. The source size $m$ can depend freely on $n,a,b,c$. In particular a fixed cost depending on the pair of couplings suffices. This version does not require rational entries, strictness or an interval cover.

## Reproduction

With the base library and the dependencies through [Interval98](../interval98/README.md) built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/armmap/check.py
~~~

The checker audits 26 statements and replays 60 declarations across seven new modules.
