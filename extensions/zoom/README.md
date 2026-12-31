# A narrow range for a necessary increase

Take the [midpoint counts](../hinge/README.md) on a cut with $n$ free bits. Let the total number of steps be $L=4k$, so each half has even length $2k$. At mark count $i$, $P_i$ counts ordinary paths and $R_i$ counts paths with an extra prescribed flip at the midpoint.

[Zoom.necessary](ZoomBracket.lean) proves the following. If the energy density becomes positive again after the first zero, there is a transition parameter $r$ and a number

$$
 \frac{98}{1049}<q=\frac{2r}{2+r}<\frac{7973}{50000}.
$$

For **every** $a<q<b$, for all sufficiently large cuts $n$ and then all sufficiently large $k$ depending on the cut, some integer $i$ satisfies

$$
 aL\le i+1<i+2\le bL,\qquad
 R_{i+1}\le P_i,\qquad P_{i+1}<R_{i+2},\qquad
 R_{i+1}P_{i+1}<R_{i+2}P_i.
$$

The same $r$ works for all neighborhoods. Here $r=1/\alpha-2$ and $q=2-4\alpha$ at this transition. The statement localizes a pair of integer indices. It gives no upper bound on the required path length.

## A sufficient integer test

[Zoom.single](ZoomBracket.lean) proves that a single transition follows if, for arbitrarily large $n$ and arbitrarily large $k$ per such $n$, one has

$$
 R_{i+2}P_i\le R_{i+1}P_{i+1}
 \quad\text{whenever}\quad
 98(4k)\le1049(i+1),\qquad 50000(i+2)\le7973(4k).
$$

These constraints cover mark fractions from about 9.34223% to 15.946%, a width of about 6.604 percentage points. They are a consequence of the [zero interval](../interval98/Interval98Bracket.lean) and [positive interval](../rise/RiseTotal.lean). In particular we use the bound on the interval of zeros ending at $1/2$. A bound on the first zero alone would not justify the left endpoint of this range.

The unbounded family of comparisons remains open. [Zoom.local_test](ZoomSearch.lean) also allows different neighborhoods for different candidate transitions. The theorem permits a test using just the upward crossings of the value one, in addition to the stronger ratio comparison above.

## Proof

Write $W(t)$ for the weighted move matrix and $v=W(t)^{L/2}\mathbf 1$. The [signed signal](../hinge/HingeSignal.lean) is $S(t)=tP(t)-R(t)$ with $P(t)=v^\top v$, $R(t)=v^\top Jv$. Here $J$ toggles the first two bits. At a fixed cut and positive $t$, let $s$ be the signed ground value of the charge and $x$ its positive normalized vector. Define

$$
 B_n(t)=n(2+t)^2+1+(t-1)^2,\qquad \lambda_n(t)=B_n(t)-s^2 .
$$

As the half-length tends to infinity through even integers, $P(t)/\lambda_n(t)^L$ converges to $(x^\top\mathbf 1)^2$, and $S(t)/\lambda_n(t)^L$ converges to $(x^\top\mathbf 1)^2s\,x^\top Tx$ with $T$ the first flip.

### Restricting the sign comparison

Suppose no positive coefficient of $S$ precedes a negative coefficient inside $[aL,bL]$. Choose the [first positive exponent](ZoomBand.lean) at or above $aL$, using $L+2$ if there is none. Call it $m$. For $0<t<r$ and $u<0<v'$ set

$$
 F(c,h,z)=\exp(-chL)P(z\exp h).
$$

Then [termwise comparison](ZoomFees.lean) gives

$$
 r^m\big[S(t)-t\exp(u) F(a,u,t)\big]\le
 t^m\big[S(r)+F(b,v',r)\big].
$$

Indeed, below $aL$ a positive term is covered by the subtraction on the left, since the [tilt factor](ZoomWeight.lean) at exponent $i$ is $\exp((i-aL)u)\ge1$. Above $bL$ a negative term is covered by the addition on the right, using the [coefficientwise bound](../shade/ShadePairing.lean) $R_i\le P_i$. The other terms have the correct sign for comparison about $m$.

The [two corrections](ZoomDecay.lean) are negligible relative to the respective $\lambda_n(z)^L$ if

$$
 \exp(-ch) B_n(z\exp h)<\lambda_n(z)
$$

for both triples $(c,h,z)=(a,u,t),(b,v',r)$. Thus a strictly positive signed value at $t$ and a strictly negative one at $r$ [force two ordered signs](ZoomLong.lean) inside the band for every sufficiently long path. [An adjacent upward crossing](ZoomBand.lean) follows between them, and the [all-length ratio estimate](../shade/ShadeSearch.lean) gives the strict product inequality.

### Choosing the tilts

A return to positive density forces an [increasing chain of roots](../turn/TurnChain.lean) with limit $r$. At the cut one longer than each root's cut, take $t$ equal to the previous root. The signed value is positive there and negative at $r$. Both squared values [are at most one](ZoomLengths.lean). For the positive one this uses the preceding null vector extended by zeros as a trial vector. The negative one is bounded using the empty configuration row of the charge.

As cuts grow along this chain, the tilted scalar bound divided by $n$ tends to

$$
 f_c(h)=\exp(-ch)(2+r\exp h)^2.
$$

The competing leading eigenvalue divided by $n$ tends to $(2+r)^2$. The [derivative](ZoomSlope.lean) at zero is $(q-c)(2+r)^2$. A fixed small negative $u$ therefore improves the bound for $c=a$ and a fixed small positive $v'$ improves it for $c=b$. [Both strict inequalities persist](ZoomScale.lean) at all sufficiently large cuts. Applying the fixed-cut argument after choosing the tilts gives the [claimed order of quantifiers](ZoomLocal.lean).

## Verification

The [audit](ZoomAudit.lean) covers 39 new theorems. The [kernel replay](records/replay.log) checks 553 declarations across 54 modules against the previously verified bound libraries. Follow the [synthesis guide](../synthesis/README.md) through the earlier zero interval using the pinned Lean version. This calculation uses the base, floor, rise, and count through interval98 modules. No point certificate at $0.12943$ is needed.

From the repository root with those prerequisites built, run

~~~sh
nice -n 10 lake env python3 -B extensions/zoom/check.py
~~~

The optional argument `--lake` selects another directory with the same prerequisite outputs.
