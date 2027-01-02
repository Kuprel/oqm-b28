# Unequal weights in the return estimate

[Reversal](TiltedReturnsFlow.lean) · [Quadratic form](TiltedReturnsRadius.lean) · [Discount](TiltedReturnsDiscount.lean) · [First and last marks](TiltedReturnsVisits.lean) · [Estimate](TiltedReturnsError.lean) · [Return counts](TiltedReturnsCost.lean) · [Main bound](TiltedReturnsResult.lean) · [Replay](records/replay.log)

Use the [singleton polynomial](../duo/README.md) $D_m$ in the two directions of a marked walk on $N=n+3$ sites. Set

$$
 d_m(a,b)=D_m(a,b)/N^{m+1},\quad c_m=d_m(0,0),\quad B=(1+a)(1+b).
$$

For $a,b\ge0$, $N\ge259$, $1\le k\le N^2$ and $k(a-b)^2\le1$, Lean proves [total_cost](TiltedReturnsResult.lean)

$$
 \sum_{m<k}\left[\frac{d_m(a,b)-c_m}{B^m}+(1-B^{-m})c_m\right]
 \le N^2\big[36009(a+b)+128032k(a+b)^2\big].
$$

Both terms on the left are nonnegative. The first counts contributions from marked returns. The second measures the loss on ordinary returns from dividing by $B^m$. Together they bound the absolute difference between the sum of the normalized returns and the [ordinary mass](../insertions/README.md). They will also control individual coefficients after multiplication by powers of $B$.

**At $k=N^2$** the sum is at most $2200000d^2$ whenever $d\ge1$, $N(a+b)\le1$ and $N^2(a+b)\le4d$. For fixed $d$ this bound is uniform in $N$, whereas the ordinary mass is at least $(N+1)/2$. The constants are conservative. The estimate alone does not resolve the single-transition problem.

## Why the two weights can differ

Write $A$ for the ordinary step divided by $N$, $J$ for the weighted marked part divided by $N$, and $W=A+J$. The reversal identity transposes $W$ on exchanging $a,b$. Its symmetric part uses the common weight $(a+b)/2$. Using a positive eigenvector of the symmetric walk gives the [form bound](TiltedReturnsRadius.lean)

$$
 x^\top W x\le (1+(a+b)/2)^2 \|x\|^2 = (B+(a-b)^2/4)\|x\|^2.
$$

Put $r=(1-1/(2k))/B$. The assumption on $a-b$ gives $x^\top (rW)x\le (1-1/(4k))\|x\|^2$. For $m<k$ the extra discount costs at most a factor two since $(rB)^m\ge1/2$.

## Stopping at two marks

Put $P=rA$, $H=rJ$, $T=P+H$ and $G(M)=\sum_{j<k}M^j$. For $q$ the singleton indicator, let $v=G(P)q$ and $z=G(T)Hv$. By [splitting at the first and last marks](TiltedReturnsVisits.lean) and allowing each piece up to $k-1$ steps,

$$
 q^\top (G(T)-G(P))q \le v^\top H(v+z).
$$

All matrices and vectors here have nonnegative entries. Since $z\le Hv+Tz$, the form bound implies $\|z\|^2\le 4k\,z^\top H v$. Both row and column sums of $H$ are at most $h=2(a+b)$. Use $t=1+4kh$. Summing the elementary inequality $2xy\le x^2+y^2$ with matrix weights gives

$$
 2t(v^\top H z+z^\top H v)\le 2h(t^2\|v\|^2+\|z\|^2).
$$

The term with $z^\top H v$ covers the cost of $\|z\|^2$. Thus $v^\top H(v+z)\le h(2+4kh)\|v\|^2$. The [escape estimate](../escape/README.md) gives $\|v\|^2\le4001N^3$.

Dividing by $N$ and removing the extra discount bounds the marked contribution by $8002h(2+4kh)N^2$. For the ordinary term, $1-B^{-m}\le m(a+b)$ and the [first moment bound](../insertions/README.md) gives $4001(a+b)N^2$. Addition gives the stated estimate.

## Verification

The [audit](TiltedReturnsAudit.lean) checks 64 statements. The [kernel replay](records/replay.log) verifies 123 declarations in thirteen new modules. Run from the project root after building the base library

~~~sh
nice -n 10 lake env python3 -B extensions/tiltedreturns/check.py
~~~
