# One interval of mark fractions must fail on every sufficiently large ring

[Uniform interval](ModalBand.lean) · [Integer test](ModalTest.lean) · [Supporting line](ModalSupport.lean) · [Mode location](ModalLocation.lean) · [Replay](records/replay.log)

Let $e$ be the thermodynamic ground energy density. Suppose $23/50\le\alpha\le\beta<1/2$ with $e(\alpha)=0$ and $e(\beta)>0$. Use the [odd walk on a periodic ring](../survival/README.md), with $N=n+3$ sites and $k=N^2$ steps. Write $c_j$ for the count with $j$ marks in total.

**Lean proves** there are $0<s<t<1/5$ and $\delta>0$ such that, for every sufficiently large $N$ and every integer $sk\le j\le tk$,

$$
 (j+1)c_{j+1} > (1+\delta)(2k-j)c_j .
$$

Thus for all large sizes the *same interval* of fractions exhibits a uniform multiplicative increase of the normalized counts $c_j/\binom{2k}{j}$. The earlier [consecutive run theorem](../runs/README.md) gives an explicit length and starting size but allows the location to change with the ring.

## A sufficient integer test

The [least zero](../synthesis/B28Verified.lean) exceeds $23/50$. To establish a single transition it suffices to prove the following.

* For arbitrarily large integers $b$, consider each integer $i$ with $0<5i<b$.
* For each such $i$ find arbitrarily large $N$, depending on $b,i$, at which the **single prescribed index** $j=\lfloor iN^2/b\rfloor$ satisfies

$$
 b(j+1)c_{j+1}\le (b+1)(2N^2-j)c_j.
$$

The test allows a relative increase of $1/b$ and the different fractions can use different sequences of rings. This is the hypothesis of [single_of_samples](ModalTest.lean). It remains open. If it fails because of a second transition, every sufficiently fine grid contains a fraction inside $(s,t)$ with $1/b<\delta$. That fraction must fail at every sufficiently large size.

## How to fix the location

In the transformed coordinate write $R(x)=1-2e((1-x)/2)$. Put $a=1-2\beta$ for the later positive point. Minimizing $e((1-y)/2)+d y$ over $[a,1/12]$ with $d=\min(1/100,e(\beta))$ gives an [interior point](ModalSupport.lean) $x$ with $R(x)\ge3/4$ and a slope parameter $0<g\le1/20$ satisfying

$$
 R(y)\le R(x)\big(1+g(y-x)\big)\qquad(a\le y\le1/12).
$$

No differentiability assumption is needed. At this one $x$ consider any index $J$ maximizing

$$
 M_j(x)=\frac{c_j}{N^k}x^j(1-x)^{2k-j}.
$$

The [finite-size bound](../tilt/TiltError.lean) controls the finite normalized eigenvalue to within $1/(2N)$ of $R$. The [walk mass](ModalPeak.lean) is bounded above by $4^N$ times its largest term. Together with the supporting line, this yields the [logarithmic comparison](ModalLog.lean)

$$
 \log M_J(y)-\log M_J(x)\le kg(y-x)+5N .
$$

Bounding each logarithm of a ratio from below by $1$ minus the reciprocal ratio gives

$$
 (y-x)\big[J-k(2y+gy(1-y))\big]\le5N .
$$

Take $y$ slightly above and below $x$ to see that $J/k$ approaches $w=2x+g x(1-x)$, uniformly in the choice of maximizer.

Comparing this mode with its predecessor bounds the [mean number of copies](ModalPrevious.lean) by $(k+1-J)x/(1-x)$. The monotonicity of the [mean number of extra moves](../runs/MarkRunOrder.lean) now extends the excess to the right. In [the proof](ModalLift.lean), $\delta=gx(1-x)/40$, $s=w+2\delta$ and $t=w+4\delta$ work.

## Reproduction

With the base library built, run at the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/modal/check.py
~~~

The checker rebuilds the imported modules, [audits](ModalAudit.lean) the 31 statements and replays all 73 declarations of the ten new modules in the Lean kernel.
