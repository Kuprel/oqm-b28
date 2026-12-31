# One prescribed excursion length per ring size

[Paths](TrailOrders.lean) · [Uniform bound](TrailIterate.lean) · [Comparison of rates](TrailSchur.lean) · [Threshold](TrailSquare.lean) · [Energy](TrailEnergy.lean) · [Interval test](TrailTest.lean) · [Replay](records/replay.log)

Let $N=n+3$, $r=1-2\alpha$ and $m=\lfloor N^2/2\rfloor$. Use the [first-return law](../hit/README.md) $L$ and put $S_N(\alpha)=L_{\alpha,N}(2m)$. This one probability uses only paths of length $2m+2$.

**A test on the transition window.** For $0.46\le\alpha\le0.47$ and $N\ge417$ compare $S_N(\alpha)$ to $2^{-9N}$.

| Result | Implication |
| --- | --- |
| $S_N(\alpha)<2^{-9N}$ | $e(\alpha)>0$ |
| $S_N(\alpha)\ge2^{-9N}$ | $E_N(\alpha)<3.12$ and $Ne(\alpha)<3.37$ |
| Passes at arbitrarily large sizes | $e(\alpha)=0$ |

The [interval criterion](TrailTest.lean) uses the first zero $p$. A single transition is equivalent to the following comparison. For each $\beta\in(p,1/2)$ there is a number $c>0$ such that at arbitrarily large sizes

$$
 c^N S_N(p)\le S_N(\beta).
$$

The factor can depend on $\beta$. If $e(\beta)>0$ there is instead a $b>1$ such that $b^{N^2}S_N(\beta)<S_N(p)$ at **all** sufficiently large sizes. Lean proves both implications. Establishing the comparison on unbounded sizes remains open.

## Cutting a long excursion

Use $0<\alpha<1/2$ and put $q=r(1-r)$. Let $K$ be the symmetric walk, $s$ the indicator of singletons, $P$ the projection that sets those coordinates to zero and $v_j=(PK)^{j+1}s$. Recall the identities

$$
 (2\alpha)^2 L(i+j)=v_i^\top v_j,\qquad \sum_j L(j)=1.
$$

Write $x$ for the least nonnegative number with $L(j)\le x^j$ for every $j$. For every integer $l>0$ we prove a [two-sided estimate](TrailIterate.lean)

$$
 \frac1{N^2}\left(\frac{q}{6}\right)^N x^{2l}\le L(2l)\le x^{2l}.
$$

Here is how to keep the cost exponential in $N$.

1. [Route any state to a fixed singleton](TrailRoute.lean) by flipping the pairs associated to a subset $T$ of sites. Every site in $T$ needs to be used only once. Flipping the pairs associated to the complementary subset gives the same result.
2. Each flip has weight at least $q/N$. Stop at the first singleton reached. At distance $k=|T|$ there are $k$ choices for the next site, each leaving a route of length $k-1$. Induction gives [total weight](TrailOrders.lean) at least $k!(q/N)^k$ for reaching a singleton within $N$ steps. This avoids counting any stopped path more than once.
3. The two bounds from the complementary choices have product at least $(q/6)^N$, since $\binom Nk\le2^N$ and $N!\ge(N/3)^N$. Thus [every starting state](TrailComplement.lean) outside the singletons satisfies $\sum_{i<N} v_i\ge D$ coordinatewise with $D=(q/6)^{N/2}$.
4. Every entry of $v_l$ is at most $\sqrt{L(2l)}$. [Take the inner product](TrailCover.lean) with $v_j$ to obtain $D L(l+j)\le \sqrt{L(2l)}\sum_{i<N} L(i+j)$. Hence $L(kl+j)\le (N\sqrt{L(2l)}/D)^k$. The [lower bound on sufficiently late even terms](../hit/HitEven.lean) implies $x^l\le N\sqrt{L(2l)}/D$.

## The gap between the two rates

Put $\rho=1-2E_N(\alpha)/N$ and $a=1-r^2$. We [prove](TrailSchur.lean)

$$
 N(\rho-a)(\rho-x)\le (2\alpha)^2(1-\rho).
$$

The factor $1-\rho$ is essential when the energy is small. The [quadratic estimates](TrailForm.lean), valid for $Pw=w$ and $t\in\mathbb R$, are

$$
 w^\top K w\le x\|w\|^2,\qquad
 (ts+w)^\top K(ts+w)\le aNt^2+\|w\|^2.
$$

To see these, use the positive vector $g=s+\sum_{j<k} b^{j+1}v_j$. For $b\ge1$ with $bx<1$, its non-singleton entries are bounded below by $D$ for $k\ge N$. There $Kg=b^{-1}g+b^kv_k$. The last term tends uniformly to zero since $v_k\le 2\alpha x^k$ coordinatewise. Apply the [weighted quadratic estimate](TrailWeight.lean) $u^\top K u\le\sum_i (Kg)_i u_i^2/g_i$. Taking $b^{-1}$ down to $x$ proves the first inequality. For the second use $b=1$ and the [total first-return bound](../hit/HitTotal.lean) $(Kg)_i\le a$ at singletons.

[Normalize](TrailOrbit.lean) the positive eigenvector of $K$ to have the form $s+w$ by summing its translations and scaling. Write $B=s^\top Kw$, $H=\|w\|^2$ and $d=(2\alpha)^2$. The one-step count gives $s^\top Ks=aN-d$. The eigenvector equations give $B=N(\rho-a)+d>0$ and $B+w^\top Kw=\rho H$. In particular $(\rho-x)H\le B$. The second quadratic estimate with $t=B/d$ gives $B^2\le d(H-w^\top Kw)$. Thus $BN(\rho-a)\le d(1-\rho)H$, which proves the gap estimate.

## The threshold

When $e=0$ the [ring error](../tilt/TiltError.lean) gives $1-\rho\le 1/(2N)$. As soon as $Nr^2\ge3/2$, the gap estimate yields $\rho-x\le1-\rho$. Therefore $x\ge1-1/N$ and [Lean bounds](TrailZero.lean) $x^N\ge1/4$. At the chosen length this implies

$$
 S_N(\alpha)\ge N^{-2}(q/24)^N.
$$

Throughout the stated window $r\ge0.06$ and $q\ge0.0564$. For $N\ge417$ the hypothesis on $Nr^2$ holds. Using $N^2\le(6/5)^N$ now [gives the threshold](TrailSquare.lean). Conversely, a pass implies $2^{-9N}\le\rho^{2m}$, so $2m(1-\rho)\le 9N\log 2$. With $2m\ge N^2-1$ this [yields the two energy bounds](TrailEnergy.lean).

The [large-size distinction](TrailTail.lean) holds for every $0<\alpha<1/2$. At zero density $S_N(\alpha)\ge(q/30)^N$ eventually, whereas at positive density $S_N(\alpha)$ decays at least as fast as $y^{2m}$ for some $y<1$.

## Verification

The [audit](TrailAudit.lean) covers 83 theorems. The [kernel replay](records/replay.log) checks 1044 declarations in 79 modules. With the base library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/trail/check.py
~~~
