# A sixth-power test for the boundary response

Write $t=1/\alpha-2$. Start with the [one-pin charge](../splice/README.md) on $n+1$ free bits and add a bit on the left with coefficient $r$. In the nonnegative ground vector of the enlarged square let $B_{n+1}(t,r)$ be the expectation of flipping the first two bits. Measure the [right derivative](../susceptibility/README.md) at zero,

$$
\chi_n(t)=\lim_{r\downarrow0} B_{n+1}(t,r)/r,\qquad Z_n(t)=1-\chi_n(t).
$$

The derivative is computed by a single linear solve. Both numbers lie in $[0,1]$.

## The test

For $t\ge1/8$, the [series theorem](CubicSeries.lean) gives

$$
e(\alpha)=0\quad\Longleftrightarrow\quad
\sum_{n\ge0} Z_n(t)^6 <\infty .
$$

At a zero the series divided by $5^6$ is at most $1/2-t^2$. Each finite partial sum satisfies a strict inequality. Thus any $m$ with

$$
\sum_{n<m}\left(\frac{Z_n(t)}5\right)^6\ge \frac12-t^2
$$

**certifies positive energy density**. The [previous proof](../amplified/README.md) gave exponent $26$ with denominator $20$ and also supplied a finite-block bound at positive density. The new bound on the sixth powers uses zero density, or a check of the energy threshold at the relevant lengths.

## The cubic estimate

Let $C=C_{n+1}(t)$, $Cu=su$, where $u$ is the positive unit ground vector of $C^2$. Write $F_m$ for the least eigenvalue of $C_m(t)^2$ and $D_n=s\langle Tu,u\rangle$ for the [first-bond deficit](../boundary/README.md). Here $T$ flips bit zero and $J$ flips the first two bits, with $J=T$ on one bit. Set $g=1+t$ and

$$
K=C^2-s^2I,\quad M=K+4(gI-J),\quad w=M^{-1}u,\quad f_i=w_i/u_i.
$$

The index $i$ here denotes a configuration. We have $w\ge0$ and $Z_n=4s\langle Tu,w\rangle$. The [finite inequality](CubicSignal.lean) is

$$
Z_n^3\le \frac{16384}{75} F_{n+1}D_n.
$$

To prove it, first [test the equation](CubicTest.lean) $Mw=u$ against $uf^2$, with products taken entrywise. The matrix $A=M+(2t+4)J$ is symmetric with nonpositive off-diagonal entries. Consequently

$$
\langle uf^2,A(uf)\rangle \ge \langle uf^3,Au\rangle,
\qquad Au=4g u+2t Ju .
$$

Indeed, pairing configurations $i$ and $j$ in the difference gives $-A_{ij}u_i u_j(f_i^2-f_j^2)(f_i-f_j)\ge0$ for each unordered pair. See [CubicBalance](CubicBalance.lean).

For $x,y\ge0$ the [scalar inequality](CubicEdge.lean) reads

$$
(2t+4)(x^2y+y^2x)
\le 2t(x^3+y^3)+2(4g-3/16)(xy)^{3/2}.
$$

The right side minus the left is nondecreasing in $t$. At $t=1/8$ it equals $a^3/4-5ab^2+69b^3/8$ with $a=x+y$ and $b=\sqrt{xy}$. Four times this expression is the sum of $(a-31b/12)^2(a+31b/6)$, $ab^2/48$ and $17b^3/864$.

Multiply by $J_{ij}u_i u_j$, substitute $x=f_i,y=f_j$ and sum. With $v=uf^{3/2}$, use $\langle v,Jv\rangle\le\|v\|^2$. Subtracting the contribution of $(2t+4)J$ leaves the [moment bound](CubicMoment.lean)

$$
\frac3{16}\sum_i u_i^2 f_i^3
\le \langle uf^2,Mw\rangle
=\|w\|^2 \le \frac{16}{25}.
$$

The last step uses $M\succeq(1+2t)I$ from the [shifted-charge estimate](../amplified/AmplifiedMass.lean). Now [Hölder's inequality](CubicHolder.lean) gives

$$
\langle Tu,w\rangle^3
\le \langle Tu,u\rangle \|Tu\|^2 \sum_i u_i^2 f_i^3
\le \frac{256}{75}\langle Tu,u\rangle .
$$

Multiplying by $64s^3$ proves the finite inequality. At zero density $F_{n+1}<1/2$, so $(Z_n/5)^3\le D_n$. Squaring and summing uses $D_n^2\le F_{n+1}-F_n$ and $F_0=t^2$. At positive density the derivative stays uniformly below one for all sufficiently large $n$.

## A sufficient comparison for one transition

Set $P(b)=6$ for $b\ge1/8$ and use the [earlier exponent](../amplified/AmplifiedHarmonic.lean) for smaller $b>0$. Fix $d>0$ and take any $\mathrm{rootLimit}<a<b\le\mathrm{lastLimit}$ with $b-a<d$. It would suffice to find a finite $L$ and any natural number $q$ for each pair such that eventually

$$
Z_n(a)^q \le L(n+1) Z_n(b)^{P(b)}.
$$

The [comparison theorem](CubicComparison.lean) also permits replacing $1/(n+1)$ on the left after division by any nonnegative weights with divergent sum. The weights can vanish at exceptional lengths. An equivalent condition allows an arbitrarily small additive error on $Z_n(a)$ before weighting. The comparison for unbounded lengths is **open**.

## Reproduction

From the project root run

~~~sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/sixth/check.py
~~~

The [checker](check.py) builds and replays 73 modules with 868 declaration types and checks the axiom lists of 39 new theorems. See the [replay record](records/replay.log) and the [axiom audit](records/axioms.txt).
