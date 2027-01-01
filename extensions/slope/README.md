# A secant test for periodic rings

[Concavity](SlopeForm.lean) · [Secant proof](SlopeInterval.lean) · [Positive vectors](SlopeRows.lean) · [Integer reduction](SlopeInteger.lean) · [Mean occupation](SlopeMean.lean) · [Limit argument](SlopeLimit.lean)

Put $t=1/\alpha-2$ and $\lambda_N(t)=2E_N(\alpha)/\alpha^2$. For each $3\le N\le 33$ we find that $\lambda_N(t)$ is **strictly increasing on the whole interval** $[0.129,0.174]$. This is the range $1000/2174\le\alpha\le1000/2129$. The numerical certificate consists of 352 interval tests in total. The [transcript](verification.log) lists the integer inequalities.

If the tests succeeded for an unbounded sequence of sizes, then for $0.4601\le p<\beta\le 1000/2129$ we could divide the comparison by $N$ and pass to the limit. This would give $e(\beta)/\beta^2\le e(p)/p^2=0$. The [limit proof](SlopeLimit.lean) allows a bounded additive error in a comparison between two fixed parameters. To conclude a single transition by this route one also needs zero density on $[1000/2129,1/2]$. The finite calculations establish neither infinite-size hypothesis.

## The concave eigenvalue

In the odd sector use the alternating gauge of the [sign rule](../../Kitaev/PeriodicRows.lean). With occupation indicators $z_j\in\{0,1\}$ let $T_j$ toggle positions $j+1$ and $j+2$ cyclically. The C++ code writes 1 for occupied, corresponding to a zero bit in the original Lean basis. The scaled matrix, after subtracting $Nt^2 I$, acts by

$$
(L_t v)_z=4(1+t)|z|v_z-\sum_{j=0}^{N-1}(2t+4z_j)v_{T_j z}.
$$

Its least eigenvalue $F(t)=\lambda_N(t)-Nt^2$ is concave since the quadratic form is affine in $t$. Given $0<a<b<c$, suppose that $F(b)\le h$ and $F(c)\ge l$ with $l-h+2Na(c-b)>0$. For $a\le x<y\le b$, the slope of $F$ on $[x,y]$ is at least the slope on $[b,c]$, hence is greater than $-2Na$. Adding $N(x+y)$ proves strict increase of $\lambda_N$ throughout $[a,b]$.

## One more expression for the density

Let $u$ be a nonnegative odd ground vector with positive mass and let $\rho_N$ be the mean of $|z|/N$ under weights proportional to $u_z$. Apply $L_t$ to the constant vector and take its inner product with $u$. Because the $T_j$ preserve the constant vector, the shifted row sum is $4t|z|-2Nt$. In terms of the [single-occupation weight](../single/README.md) $W_N$, this gives

$$
\frac{\lambda_N(t)}{N}=t^2+t(4\rho_N-2),\qquad
\rho_N=\frac12-\frac t4+\frac{tW_N}{4N}.
$$

For every fixed $t>0$ the ground energy density vanishes exactly when $\rho_N\to 1/2-t/4$. The proof in [SlopeMean.lean](SlopeMean.lean) covers every ring size and proves the limit equivalence independently of the numerical tests.

## Integer tests

For a strictly positive test vector $v$, the minimum and maximum of $(L_t v)_z/v_z$ bound $F(t)$ from below and above. The weighted average with weights $u_z v_z$ equals $F(t)$. The vector need only be specified on odd words. It is constant on rotation orbits, and the program counts each of the $N$ terms at every representative with its full multiplicity. The count of odd words modulo rotation is given independently by Burnside's formula in [audit.py](audit.py).

Write $D=4000$ and $C=10^6$. At mesh index $p$ the program constructs a positive integer vector by rounding a floating-point proposal. The proposal is checked afresh. It uses the integer product $DC L_{p/D}v$. Dividing each component by $v_z$ and rounding toward zero changes it by less than one, so the minimum minus one and the maximum plus one are valid bounds in units of $1/(DC)$.

Each line marked `cell` gives the size, three integer indices $a,b,c$, the upper bound $h$ at $b$, the lower bound $l$ at $c$, and the positive integer
$$
D(l-h)+2aN(c-b)C.
$$
Thus the real interval $[a/D,b/D]$ is covered. The next cell begins at $b$. The first starts at $516$ and the last reaches at least $696$.

Vectors are bounded by $2^{52}$ and there are at most 33 summands in each raw sum. Those sums are below $2^{58}$. With $p\le850$, the integer products including the factor $C$ have magnitude below $2^{94}$ and are formed with signed 128-bit arithmetic. The program also bounds each quotient in magnitude by $2^{59}$ before converting to a signed 64-bit integer. It forms the gap in 128-bit arithmetic.

The [33-site calculation](boost.cpp) uses 64-bit words and 32-bit class labels for 130,150,588 rotation classes. It extrapolates from up to four previous proposals. The same integer checks apply to every row. Its [18 cells](verification.log) extend the calculation through 33 sites.

## Reproduction

Run at the repository root after the [Lean setup](../../README.md#verify-the-proofs). The Lean checker audits 34 results and replays 244 declarations across 12 modules, including the dependencies. Its [log](../../verification/lean438/Slope.log) covers the mathematical reduction. The C++ computations supply its integer-vector hypotheses.

```sh
nice -n 10 lake env python3 -B extensions/slope/check.py
python3 extensions/slope/audit.py
c++ -std=c++17 -Wall -Wextra -O3 -fno-fast-math -march=native extensions/slope/slope.cpp -o /tmp/b28-slope
nice -n 10 /tmp/b28-slope 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 > /tmp/b28-slope.log
c++ -std=c++17 -Wall -Wextra -O3 -fno-fast-math -march=native extensions/slope/boost.cpp -o /tmp/b28-boost
nice -n 10 /tmp/b28-boost 33 > /tmp/b28-boost.log
tail -n +2 /tmp/b28-boost.log >> /tmp/b28-slope.log
python3 extensions/slope/audit.py /tmp/b28-slope.log
```

The numerical calculation needs a 64-bit machine and a compiler with signed 128-bit integers. The log audit alone checks coverage, orbit counts and secant arithmetic. Repeating the C++ calculation also checks every underlying row. Different floating-point proposals may give different valid integer enclosures.
