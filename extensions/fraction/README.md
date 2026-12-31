# Recovering the energy density from one pair of endpoints

[Finite estimate](FractionLimit.lean) · [Monotonicity test](FractionOrder.lean) · [Relaxed condition](FractionTransfer.lean) · [Necessary decrease for a second transition](FractionSquare.lean) · [Replay](records/replay.log)

On $N\ge3$ sites count [paths](../survival/README.md) of length $L$ with $j$ marks. Write $c_j$ for their number, $d_j$ for the number with just one occupied site at each end and $r_j=d_j/c_j$. The two occupied sites can differ. Here are two consequences of one spectral estimate.

* To prove a single transition in B28 it would suffice to show that for every positive integer $q$ there is some $N\ge q$ such that at $L=N^2$
  $$q\,d_i c_j\le N\, d_j c_i\qquad(0\le i<j\le L).$$
  The fractions may decrease. A largest factor of decrease that is $o(N)$ along some unbounded sequence suffices.
* A stronger test would imply that $e(\alpha)/(1-2\alpha)^2$ is nonincreasing on $(0,1/2)$. For each positive integer $m$ it suffices to have $r_0\le\cdots\le r_L$ at one size $N\ge m$ and one length $L>Nm$, of either parity.

Both implications are formalized in Lean. The hypotheses at unbounded sizes are open. The [integer checks](../endpoint/records/fractions.log) for two lengths near $N^2$ give strictly increasing fractions for $3\le N\le22$.

## A uniform estimate

Let $M=2^{N-1}$, $0<\alpha<1/2$, $s=(1-2\alpha)/(2\alpha)$ and
$$
P_L=\sum_j c_j s^j,\qquad D_L=\sum_j d_j s^j,\qquad
f_{N,L}(\alpha)=\frac{M}{N}\frac{D_L}{P_L}.
$$
Theorem `accuracy` gives
$$
\left|(1-2\alpha)^2 f_{N,L}(\alpha)-2e(\alpha)\right|\le\frac{9}{m}
\qquad(1\le m\le N,\ Nm<L).
$$
It holds for every ring and does not assume any order of the fractions. Thus the weighted fractions recover the density when both $N$ and $L/N$ tend to infinity.

### Controlling the negative eigenvalues

Write $K$ for the symmetric step matrix and $F=N(1+s)^2$. The top eigenvalue of $K/F$ is $\rho=1-2E_N(\alpha)/N$. Set $g_L=P_{L+1}/(F P_L)$. The [return identity](../returns/README.md) gives $(1-2\alpha)^2 f_{N,L}=1-g_L$.

For an ordinary move let $A_i$ act at site $i$. Let $X_i$ flip the two following bits without testing the site, and let $Z_i$ be $1$ on empty sites and $-1$ on occupied ones. In the order of quadratic forms,
$$
K\succeq(1+s)\sum_i A_i,\qquad
2A_i\succeq Z_i+X_i,\qquad Z_i+X_{i-1}\succeq-\tfrac{10}{7}I .
$$

The first difference sums the extra moves on empty sites, each contributing $s(I+X_i)$ there. The second difference is $I-X_i$ on empty sites and $I+X_i$ on occupied ones. For the third, $X_{i-1}$ interchanges a pair on which $Z_i$ has opposite signs. On that pair $Z_i+X_{i-1}$ squares to $2I$. The [Lean proof](FractionLocal.lean) uses a rational sum of squares.

Put $d=5N(1+s)/(7F)$. Summing gives $K/F\succeq-d I$. The [minimum row sum](FractionRate.lean) gives $7d\le5g_L$ and $7d\le5\rho$.

### From two steps to one

For $u=g_{2k}$, $v=g_{2k+1}$ and $z=\sqrt{uv}$, the [two-step envelope](../endpoint/EndpointEnvelope.lean) gives
$$
u\le\rho,\qquad z\le\rho,\qquad \rho^{2k}\le2^N z^{2k}.
$$
When $Nm\le 2k$, it follows that $m(\rho-z)\le1$ by $(1+1/m)^m\ge2$. For $W=K/F$, the product $(\rho I-W)(W+dI)$ is positive semidefinite. Testing it on $W^k\mathbf1$ gives the [moment bound](FractionMoment.lean)
$$
z^2\le(\rho-d)u+\rho d .
$$
Hence $(\rho-d)(\rho-u)\le 2\rho(\rho-z)$ and $u(v-\rho)\le d(\rho-u)$. Also $\rho v\ge z^2$. Combining the bounds,
$$
0\le\rho-u\le7/m,\qquad -2/m\le v-\rho\le5/m.
$$
For $L>Nm$, its even part $2\lfloor L/2\rfloor$ is at least $Nm$. Use $|E_N-Ne|\le\sqrt2\,\alpha<1$ to obtain the uniform estimate.

## How much decrease is necessary?

Suppose $1\le q\le m\le N$, $Nm<L$ and $q r_i\le m r_j$ whenever $i<j$. For $0<\alpha<\beta<1/2$,
$$
q f_{N,L}(\beta)\le m f_{N,L}(\alpha).
$$
To see this, [pair the terms](FractionDrops.lean) with indices $i,j$ after clearing denominators. If $x=s(\beta)$ and $y=s(\alpha)$, then $x^i y^j\ge x^j y^i$ for $i<j$. Each paired difference is nonnegative using $m\ge q$ and $m d_j c_i\ge q d_i c_j$. The diagonal terms also have the correct sign.

If $e(\alpha)=0$, the uniform estimate at precision $m$ for $\alpha$ and precision $q$ for $\beta$ now gives $q e(\beta)\le 9$. In particular, if $e(\beta)>0$, choose any integer $q>9/e(\beta)$. **Every** row with $q\le m\le N$ and $Nm<L$ must then have a decrease $q r_i>m r_j$ at some $i<j$. Take $m=N-1$ for square length. Equivalently, the first test above, applied with $2q$ in place of $q$, suffices to transfer the first zero to every later interior parameter. The endpoint $1/2$ is a known zero.

With ordered rows, apply the same comparison with $q=m$ and pass to arbitrarily large $m$. This proves the second assertion.

## Exact checks at every length through the square

Across all sizes from 3 through 22, an [integer computation](records/ratios.log) checks **577,588 strict inequalities** between adjacent endpoint fractions over all lengths $1\le L\le N^2$. This is finite evidence for the stronger test.

The [C++ program](../pathgap/packed.cpp) uses rotation orbits and packs a row of nonnegative integer coefficients into a single integer. The digit width exceeds the bit length needed for a path count with up to $N^2+(N\bmod2)+2$ steps, using at most $4N$ choices per step. The program derives each endpoint count from two successive free rows by the return identity. Its last residue comes from the top coefficient of the extra free row at $N^2+1$.

From the repository root in Bash, with GMP installed, run

~~~sh
nice -n 10 g++ -std=c++17 -O3 extensions/pathgap/packed.cpp -lgmpxx -lgmp -o /tmp/b28-count
nice -n 10 /tmp/b28-count --joint {3..22} >/tmp/b28-walk.log 2>/tmp/b28-ratios.log
diff -u extensions/fraction/records/ratios.log /tmp/b28-ratios.log
nice -n 10 /tmp/b28-count --chart {3..9} >/tmp/b28-chart.txt
nice -n 10 python3 -B extensions/fraction/small.py /tmp/b28-chart.txt
~~~

The chart mode prints $N,L,j,c_j,d_j$ for the first even length $L\ge N^2$. The [Python check](small.py) directly advances both tables on all configurations of odd occupation through nine sites. It verifies the inequalities, the residues and each pair of coefficients in these seven chart rows.

## Verification

The namespace is `Theory.KitaevPauli.Ring.Fraction`. The Lean index $n=N-3$ allows the size parameter to range over all natural numbers. The [audit](FractionAudit.lean) checks 39 theorems. The independent replay covers 656 declarations in 46 modules, including 35 prerequisites.

From the project root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/fraction/check.py
~~~
