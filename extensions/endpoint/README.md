# Detecting zero density by looking at just the endpoints

[One length](EndpointTest.lean) · [Two lengths](EndpointDensity.lean) · [Counts](records/fractions.log) · [Kernel replay](records/replay.log)

Let $N\ge 3$. In the [marked walk](../survival/README.md), take $c_{L,j}$ to be the number of paths of length $L$ with $j$ marks. Of those paths, $d_{L,j}$ start with exactly one occupied site and end with exactly one occupied site. The two sites may differ. All the denominators below are [strictly positive](EndpointSupport.lean).

A sufficient condition for a **single transition** in B28 is that for arbitrarily large $N$, at some even $L\ge N^2$, the following fractions are in increasing order, allowing ties.

$$
\frac{d_{L,0}}{c_{L,0}}\ \le\
\frac{d_{L,1}}{c_{L,1}}\ \le\ \cdots\ \le\
\frac{d_{L,L}}{c_{L,L}}.
$$

[Lean proves this implication](EndpointTest.lean) in `single_of_one_test`. Proving the hypothesis at arbitrarily large sizes remains open. The [finite data](records/fractions.log) give strict inequalities through 22 sites.

## Why one length works

Set $M=2^{N-1}$, $0<\alpha<1/2$ and $s=(1-2\alpha)/(2\alpha)$. Use the polynomials $P_L(s)=\sum_j c_{L,j}s^j$ and $D_L(s)=\sum_j d_{L,j}s^j$. Define

$$
Z_L=\frac{P_L(s)}{[N(1+s)^2]^L},\quad
g_L=\frac{Z_{L+1}}{Z_L},\quad
S_L=M(1-2\alpha)^2\frac{D_L(s)}{P_L(s)}.
$$

By the [exact recurrence](../returns/README.md), $S_L=N(1-g_L)$. If the fractions are ordered, then $D_L(s)/P_L(s)$ is increasing in $s$. Indeed, for $0\le x\le y$, pairing the terms at $i<j$ in $P_L(x)D_L(y)-P_L(y)D_L(x)$ gives

$$
(c_{L,i}d_{L,j}-c_{L,j}d_{L,i})(x^iy^j-x^jy^i)\ge 0.
$$

Thus [the score](EndpointSingle.lean) $S_L$ is nonincreasing in $\alpha$. The following estimates for the total periodic energy $E_N$ hold independently of the order condition for every even $L\ge N^2$.

$$
2E_N(\alpha)\le S_L\le 4E_N(\alpha)+2.
$$

Since $|E_N-Ne(\alpha)|\le\sqrt{2}\alpha$, the [zero test](EndpointTest.lean) is exact.

* When $e(\alpha)=0$, every such score is at most 5.
* If the scores stay bounded for one such length per size along any unbounded sequence of sizes, then $e(\alpha)=0$.

For the first zero $p$ of $e$, an ordered row therefore transfers the bound at $p$ to every $\alpha\in(p,1/2)$. The endpoint $\alpha=1/2$ is already a zero.

### Derivation of the estimates

Put $\rho=1-2E_N/N$ and $R_L=Z_{L+2}/Z_L$. For even $L=2k$, Cauchy–Schwarz applied to powers of the symmetric step matrix gives [log-convexity](EndpointPair.lean) of $Z_{2k}$ in $k$. Multiplying the successive ratios, using $Z_{2k}\ge\rho^{2k}$ and $Z_0\le 2^N$, and applying the upper spectral bound yields the [envelope](EndpointEnvelope.lean)

$$
\rho^{2k}\le 2^N R_{2k}^k,\qquad R_{2k}\le\rho^2.
$$

For $2k\ge N^2$ this gives $N(\rho-\sqrt{R_{2k}})\le1$. The recurrence gives $g_{2k+1}\le 1$ and the Rayleigh quotient gives $g_{2k}\le\rho$. Hence $R_{2k}\le g_{2k}\le\rho$. Apply $1-R_{2k}\le2(1-\sqrt{R_{2k}})$ to obtain the score estimates.

### Two adjacent lengths

If the fractions are ordered at both $L$ and $L+1$, $R_L=g_Lg_{L+1}$ is nondecreasing in $\alpha$. Comparing the envelopes at $0<\alpha<\beta<1/2$ gives [a finite bound](EndpointDensity.lean)

$$
E_N(\beta)\le E_N(\alpha)+1/2.
$$

If the two tests hold at arbitrarily large sizes, the energy density itself is nonincreasing on $(0,1/2)$.

## Verification

The Lean namespace is `Theory.KitaevPauli.Ring.Endpoint`. Its size argument is $n=N-3$. The [audit](EndpointAudit.lean) checks 50 statements. The independent [kernel replay](records/replay.log) covers 532 declaration types in 33 modules, including 25 prerequisites. No finite computation enters these proofs.

The [integer calculation](../pathgap/packed.cpp) uses $L=N^2+(N\bmod 2)$ at each size from 3 through 22. It computes $P_L,P_{L+1},P_{L+2}$ by splitting paths in the middle and recovers $D_L,D_{L+1}$ by the recurrence. All 7,620 adjacent cross-products at the two lengths have strict sign. The last column records the leading coefficient of $P_{L+2}$ modulo $10^9+7$. All comparisons use the full integers.

As an independent check, [verify.py](verify.py) counts both types of paths by following each move on the full configuration set through nine sites. It reproduces the first seven [records](records/direct.log), including all 575 strict tests, without using the recurrence to compute the singleton counts.

Run from the project root with the base library built. The C++ command uses Bash brace expansion and requires GMP.

~~~sh
d=extensions/endpoint
nice -n 10 lake env python3 -B "$d/check.py"
nice -n 10 python3 -B "$d/verify.py" "$d/records/fractions.log" > /tmp/b28-direct.log
diff -u "$d/records/direct.log" /tmp/b28-direct.log
nice -n 10 c++ -O3 -std=c++17 extensions/pathgap/packed.cpp -lgmpxx -lgmp -o /tmp/b28-packed
nice -n 10 /tmp/b28-packed --endpoints {3..22} > /tmp/b28-fractions.log
diff -u "$d/records/fractions.log" /tmp/b28-fractions.log
~~~
