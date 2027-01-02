# Strict comparison of the walk weights at short times

[Strict comparison and decay](LightWalkCompare.lean) · [Normalization](LightWalkSurvival.lean) · [Exact identity](LightWalkDual.lean) · [Interpolation](LightWalkGain.lean) · [Norm bound](LightWalkBridge.lean) · [Replay](records/replay.log)

On $N=n+3$ sites let $M=2^{N-1}$ and write $P_k(s)$ for the sum of entries of the $k$th power of the [walk matrix](../survival/SurvivalWalk.lean). Both directions of a marked step have weight $s$. Put

$$
 m_k(s)=\frac{P_k(s)}{MN^k(1+s)^{2k}},\qquad
 b_s=\frac{1+2s}{(1+s)^2}.
$$

Lean proves the following two statements for any integer $d\ge\lceil k/2\rceil$.

* If $0\le t<s$, $1\le k<N$ and $16d<Ns^2$, then **$m_k(s)<m_k(t)$**. This compares the full sums over both mark counts.
* If $s>0$, $16d\le Ns^2$ and $\ell\ge k$, then **$m_\ell(s)\le(1-\frac12(s/(1+s))^2)^k$**. There is no upper limit on $\ell$.

In particular, for fixed $s>0$ use $d=\lfloor Ns^2/16\rfloor$ and $k=2d$ in the second bound to obtain exponential decay in $N$ at $\ell=N^2$ for sufficiently large $N$. This does not establish the ordering at $\ell=N^2$ required by the [single-transition test](../survival/README.md). The [quadratic-length coefficient comparison](../quadraticcounts/README.md) treats a growing range of counts individually.

## A walk on sets of sites

Write $S\triangle v$ for toggling membership of $v$ in $S$. Define a matrix $L(a,z)$ by summing the following choices over all sites $v$.

* If $v+1$ and $v+2$ have equal membership in $S$, stay at $S$ with weight one. Otherwise move to $S\triangle v$ with weight $a$.
* In either case also allow $S\triangle(v+1)$ with weight $z$.

Let $H_j(a,z;S)=(L(a,z)^j)_{S,\varnothing}$. Set $a_s=1/(1+2s)$ and $z_s=s/(1+2s)$. With $U$ the set of all sites, the [exact identity](LightWalkDual.lean) is

$$
 m_k(s)=b_s^k\frac{H_k(a_s,z_s;\varnothing)-H_k(a_s,z_s;U)}{N^k}.
$$

Indeed, multiplying by the [spin sign](../untouched/README.md) on $S$ and summing over odd configurations gives initial values $M,-M,0$ for the empty set, the full set and all other sets. The [step equation](LightWalkFlux.lean) acts by $(1+2s)L(a_s,z_s)$ and commutes with taking complements. A step changes the size by at most one. Hence the term at $U$ vanishes for $k<N$.

## A bound from the midpoint of a walk

For $0\le a\le1$, $z\ge0$ and $r>0$ with $d\le r^2N$, Lean proves

$$
 N^k\le H_k(a,z;\varnothing)\le N^k(1+2zr)^k.
$$

The lower bound keeps only paths that stay at the empty set. For the upper bound, consider vectors supported on sets of size at most $d$. In the first choice of move each site acts by a weighted involution with norm at most one. For the second choice use $2xy\le r x^2+y^2/r$ with the smaller set first. At a set $S$ the total coefficient from the hypercube edges is bounded by $Nr+|S|/r\le2Nr$. Together these give the [form estimate](LightWalkForm.lean)

$$
 2\langle f,L g\rangle\le N(1+2zr)(\|f\|^2+\|g\|^2).
$$

Each vector $H_j$ is supported on sets of size at most $j$. Taking $f=H_{j+1}$ and $g=N(1+2zr)H_j$ bounds the norm up to time $d$. The matrix is symmetric, so splitting a return into lengths at most $d$ and using Cauchy–Schwarz gives the claim. Taking $r=s/4$ and using [monotonicity in time](LightWalkSurvival.lean) gives the decay bound.

## Comparing two arbitrarily close weights

For $t<s$ set $\theta=2(s-t)/(2s-t+2st)$. Then $0<\theta\le1$, $a_s\le a_t$ and $z_s\le z_t^{1-\theta}(2z_s)^\theta$. The latter follows from the weighted harmonic mean for $t>0$, with $t=0$ handled separately. Abbreviate $H_k(a,z;\varnothing)$ to $H(a,z)$.

The [weighted arithmetic and geometric mean argument](LightWalkMix.lean) sums the pathwise comparison with weights $1-\theta,\theta$ at $(a_t,z_t)$ and $(a_s,2z_s)$. The factors $p=(1+4\theta z_s r)^k$ and $q=p/(1+4z_s r)^k$ satisfy $p^{1-\theta}q^\theta\ge1$. Thus

$$
 H(a_s,z_s)\le(1-\theta)pH(a_t,z_t)+\theta qH(a_s,2z_s)
 \le pH(a_t,z_t).
$$

The last step uses both bounds from the midpoint estimate. The [normalization inequality](LightWalkScale.lean) is

$$
 b_s(1+4\theta z_s r)\le b_s+\frac{4r}{s}(b_t-b_s).
$$

When $4r<s$, this is strictly below $b_t$. Choosing $r=\sqrt{d/N}$ proves the strict comparison.

## Verification

The [audit](LightWalkAudit.lean) covers 72 statements. The kernel replay checks 164 declarations in thirteen new modules. From the project root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/lightwalk/check.py
~~~
