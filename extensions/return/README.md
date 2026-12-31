# A single matrix entry detects zero bulk density

Let $e(\alpha)$ be the periodic ground energy density and $p$ its first zero on $[0,1/2]$. For $t>0$ put $\alpha=1/(2+t)$. The following [test](ReturnSigns.lean) uses explicit integer polynomials $P_n$ of degree $4n^2$, with $n\ge 1$.

$$
e(\alpha)=0
\quad\Longleftrightarrow\quad
P_n(t)<0\text{ for every }n\ge 1
\quad\Longleftrightarrow\quad
P_n(t)\le 0\text{ for arbitrarily large }n.
$$

The [interval theorem](ReturnInterval.lean) gives an equivalent form of the single-transition question.

> For each integer $n\ge 1$, can one find an integer $m>n$ and a positive rational $r$ with $P_n<0$ on $[0,r]$ and $P_m>0$ on $[r,\infty)$?

The answer for all $n$ is open. The [finite checks](records/brackets.log) below give such pairs for $1\le n\le 16$, with $m=n+1$. The two polynomials in a pair have different sizes. The separating rational need not be the physical transition point.

## The polynomials

Use the [one-pin charge](../splice/README.md) $C=C_n(t)$ with $n$ free bits and $N=n+1$ sites. Let $\delta$ be the vacuum coordinate vector. Write

$$
d=N(3+t)^2,\qquad T=dI-C^2,\qquad
A_{n,m}=\langle\delta,T^{2m}\delta\rangle,\qquad B_{n,m}=d^{2m}.
$$

The [matrix](ReturnVacuum.lean) is the step in the [power test](../walk/README.md) plus $NI$. The shift makes the reference coefficients binomial. Since $\Gamma=C_n(1)-C_n(0)$ satisfies $\Gamma^2=NI$, $T$ is affine in $t$. Its constant and linear parts are entrywise nonnegative. Thus $A_{n,m}$ is an integer polynomial of degree at most $2m$. Define

$$
P_n=B_{n,n^2}-4^n A_{n,n^2}.
$$

In [ReturnPolynomial.lean](ReturnPolynomial.lean), `returns`, `reference` and `witness` implement $A,B,P$ respectively. The [binomial formula](ReturnProfile.lean) gives the leading coefficient of $P_n$ as $N^{2n^2}$ for $n\ge 1$.

## Why the threshold works

Let $s$ be the positive signed ground eigenvalue of $C$ and put $z=s^2$. The largest eigenvalue of $T$ is $d-z>0$. Its normalized positive eigenvector has vacuum coordinate at least $2^{-n/2}$. The [two bounds](ReturnVacuum.lean) are

$$
2^{-n}(d-z)^{2m}\le A_{n,m}\le(d-z)^{2m}.
$$

If $e(\alpha)=0$, the [splice bound](../splice/SpliceBound.lean) gives $z<1/2$ at every length, hence $4nz<d$. Bernoulli's inequality gives $d^{2n}<2(d-z)^{2n}$. Raising to the power $n$ and using the lower bound gives $P_n<0$.

Conversely, $P_n\le 0$ gives $d^n\le 2(d-z)^n$ by the upper bound. Bernoulli's inequality now gives $nz\le d$, so $z\le 2(3+t)^2$. A [bound along arbitrarily large lengths](ReturnTest.lean) forces zero density. At positive density the signs are therefore eventually strictly positive. [Compactness](ReturnCompact.lean) makes this eventual positivity uniform on a closed ray strictly past the last zero in the $t$ variable.

## A sufficient coefficient inequality

For $a_i=[t^i]A_{n,m}$ and $b_i=[t^i]B_{n,m}$ put

$$
u_i=\frac{a_i}{b_i},\qquad
b_i=N^{2m}\binom{4m}{i}3^{4m-i}
\qquad (0\le i\le 4m).
$$

Lean gives the following [unconditional inequalities](ReturnProfile.lean) at every $n$ and $m\ge 1$.

$$
u_0=u_1=1,\qquad
0<u_i\le 1\quad(0\le i\le 2m),\qquad
u_i=0\quad(2m<i\le 4m).
$$

For the lower bound, [staying at the vacuum](ReturnLower.lean) gives $A_{n,m}\ge (1+t)^{2m}$ coefficient by coefficient. For the upper bound let $w=\Gamma\delta$. Since $C\delta=tw$ and $C$ commutes with $T$, one has the [polynomial identity](ReturnDefect.lean)

$$
B_{n,m}-A_{n,m}
=t^2\sum_{j=0}^{2m-1}d^{2m-1-j}\langle w,T^j w\rangle .
$$

Every summand has nonnegative coefficients by [entrywise positivity](ReturnPaths.lean) and $w\ge 0$. The factor $t^2$ gives equality at the first two indices.

For $m=n^2$, nonincreasing $u_i$ would make the signs of $P_n$ switch just once from negative to nonnegative, when $u_i$ reaches or falls below $4^{-n}$. Log concavity $u_i^2\ge u_{i-1}u_{i+1}$ for $1\le i<2m$ would suffice. [ReturnOrder.lean](ReturnOrder.lean) proves that either property at arbitrarily large lengths implies a single transition. A second transition would force a strict increase somewhere in every sufficiently long row.

## What was checked

From the project root, after fetching the mathlib cache, run

~~~sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/return/check.py
~~~

The [checker](check.py) compiles the 14 modules and their 35 project prerequisites into a fresh directory, replays [551 declaration types](records/replay.log) with no skipped entries and checks [90 axiom lists](records/axioms.txt). The calculations below are separate from Lean.

For $1\le n\le 17$ (through 18 sites), the normalized coefficients decrease strictly after $u_1$ on their positive support. All 3,553 interior log concavity comparisons are strict. Each row of $P_n$ has a strictly negative prefix and a strictly positive suffix. The column `split` is the first positive index starting at zero. Each SHA-256 digest uses all $4n^2+1$ signed coefficients of $P_n$ in increasing degree order, in decimal ASCII with a line feed after each integer.

### Integer checks

For a bit string $x$ of weight $h$, the diagonal of $T$ is $9N-4h+(6N-4h)t$. A flip at $j$ and $j+1$ has weight $2t+4x_{j-1}$, with $x_{-1}=0$ and the last flip affecting only bit $n-1$. At $t=1$ the row sum is at most $15N-8h+2n+4h\le17N$. Hence a coordinate of $T^j\delta$ has coefficient sum at most $(17N)^j$ and the coefficient sum of $A_{n,m}$ is at most $2^n(17N)^{2m}$.

* [polys.py](polys.py) evaluates $T^m\delta$ at a power of two strictly exceeding the last bound. This recovers every coefficient from unsigned digits of the squared norm. The script checks three evaluations at $0,1,-2$ by applying the charge twice per step. It uses Python 3.10 or later and python-flint. The [records](records/coefficients.log) run through $n=14$.
* [packed.cpp](packed.cpp) widens the digit slots as it goes. At step $j$ each digit has at least $j\lceil\log_2(17N)\rceil+n+1$ bits. The final dot product doubles the last width. These choices prevent carries between slots. [packed.py](packed.py) checks the resulting coefficients and compares the norm at $0,1,-2,257$ modulo $2^{31}-1$ by direct charge applications. It uses NumPy and the C++17 program uses GMP. The [records](records/packed.log) run through $n=17$. Both digests agree at every shared length.

For short runs use

~~~sh
cd extensions/return
nice -n 10 python3 -B polys.py --last 9 > /tmp/return-a.log
nice -n 10 g++ -O3 -std=c++17 packed.cpp -lgmp -o /tmp/return-b
nice -n 10 python3 -B packed.py /tmp/return-b --last 9 > /tmp/return-b.log
cmp /tmp/return-a.log /tmp/return-b.log
head -n 9 records/coefficients.log | cmp - /tmp/return-a.log
~~~

For the full checks set `--last 14` and `--last 17` respectively. Each accepts `--first` to start at a later length. The largest rows require several gigabytes.

### Rational endpoints

[brackets.cpp](brackets.cpp) uses directed integer rounding to enclose $(T/d)^{n^2}\delta$ at rational arguments $t=k/65536$ in $[0,8]$. It starts with $2^{55}\delta$ and divides by the exact common denominator at each step, rounding down or up. All entries of the step are nonnegative, so this encloses every coordinate. The scaled row numerator is at most $81N\cdot 65536^2$ before multiplication by the vector. Every coordinate is checked to be below $2^{60}$, so for $n\le 20$ a row accumulator fits into 128 bits. The final sum of squares also has an explicit overflow check.

The program checks strict signs on both sides of the target squared norm $2^{110-2n}$. In [each row](records/brackets.log), $P_n$ is negative at the lower endpoint and positive at the upper endpoint. The bracket for $n+1$ lies strictly below the one for $n$. Its upper endpoint is a valid $r$ for the pair by [cover_of_splits](ReturnInterval.lean). Reproduce the brackets with a compiler supporting unsigned 128-bit integers.

~~~sh
cd extensions/return
nice -n 10 g++ -O3 -std=c++17 brackets.cpp -o /tmp/return-brackets
nice -n 10 /tmp/return-brackets 17 | cmp - records/brackets.log
~~~
