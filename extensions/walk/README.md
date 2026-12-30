# A test of degree at most twice the number of steps

Let $p$ be the first zero of the periodic energy density $e$ in $[0,1/2]$. [Theorem single_of_square](WalkSigns.lean) gives a sufficient condition for $e$ to vanish on $[p,1/2]$.

> For arbitrarily large integers $n$, the polynomial $F_{n,n^2}$ defined below has no negative coefficients.

The condition remains open. The [integer computation](records/coefficients.log) checks it for $0\le n\le 14$ (through 15 sites). All 2,045 coefficients in these rows are strictly positive. These finite computations run separately from Lean.

[Theorem negative_pairs](WalkTest.lean) gives a stronger obstruction to a second transition. If there is one, there are $0<b<c<1$ and an integer $K$ such that

$$
F_{n,kn}(t)<0\quad\text{for every }n,k\ge K\text{ and every }t\in[b,c].
$$

Consequently it would even suffice to prove nonnegativity at each rational $t\in(0,1)$ for a sequence of pairs $n,k$ tending to infinity. The sequence can depend on $t$.

## The polynomial

Use the [one-pin charge](../splice/README.md) $C_n(t)$ with $n$ free bits, $N=n+1$ sites and $\alpha=1/(2+t)$. Let $\delta$ be the vacuum coordinate vector. Define

$$
\Gamma=C_n(1)-C_n(0),\qquad
D(t)=8+6t+t^2,\qquad
M(t)=N D(t) I-C_n(t)^2 .
$$

The matrix $M$ is affine because $C_n(t)=C_n(0)+t\Gamma$ and $\Gamma^2=N I$. Put

$$
x_m=M^m\delta,\qquad y_m=M^m\Gamma\delta,\qquad
F_{n,m}=y_m^\top\Gamma x_m .
$$

The polynomial has integer coefficients and degree at most $2m$. Lean checks [the cancellation](WalkPencil.lean), [evaluation and degree](WalkInteger.lean). At nine sites the new test takes 64 steps and has degree 128. The [inverse moment test](../momentsum/README.md) at the same size has degree 4,608.

## Why these vectors suffice

Write $s_n^2=\min_{\|u\|=1}\|C_n(t)u\|^2$ and $L_n=s_n^2/N$. For $n,k\ge1$ and $t>0$, [error_bound](WalkRate.lean) gives

$$
L_n \le \frac{\|C_n(t)x_{kn}\|^2}{N\|x_{kn}\|^2}
\le L_n+\frac{D(t)}{k+1}.
$$

The estimate uses no spectral gap. Here is the argument.

1. The [block recursion](WalkNorm.lean) gives $C_n^2\le N D(t) I$. The largest eigenvalue of $M$ is $\rho=N(D(t)-L_n)>0$.
2. Reflecting the positive ground vector from the opposite end gives a [unit eigenvector](WalkSeed.lean) of $M$ at $\rho$ whose squared vacuum coordinate is at least $2^{-n}$. The flat vacuum row of the Walsh matrix and positivity at the opposite end give this bound. Thus $\|x_m\|^2\ge 2^{-n}\rho^{2m}$.
3. Set $a=\rho k/(k+1)$. If $x_m^\top M x_m<a\|x_m\|^2$, the [backward estimate](WalkPower.lean) gives $\|x_m\|^2\le a^{2m}$. At $m=kn$ this contradicts the preceding lower bound because $(k/(k+1))^k\le1/2$. See [WalkRatio](WalkRatio.lean).
4. The charge commutes with $M$ and $C_n(0)\delta=0$, so $C_n(t)x_m=t y_m$. At fixed trial vector $x_m$ the [energy response](WalkPair.lean) to changing $t$ is $2t F_{n,m}(t)/(N\|x_m\|^2)$.
5. If the density returns to a positive value after its first zero, [negative_window](../descent/FallTest.lean) forces a strictly negative response on a fixed interval for **all** sufficiently accurate trial vectors at **all** large lengths. Step 3 gives that accuracy uniformly, since $D(t)\le15$ on $[0,1]$. This proves the obstruction above.

## Reproduction

Run from the repository root using the pinned Lean toolchain.

~~~sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/walk/check.py
~~~

The [kernel record](records/replay.log) covers 393 declaration types in 36 modules with no skipped entries. The [54 theorem audits](records/axioms.txt) use only the standard Lean axioms.

The [separate coefficient verifier](integer.py) uses Python and python-flint. A quick check can stop at nine free bits.

~~~sh
nice -n 10 python3 -B extensions/walk/integer.py --last 14 > /tmp/b28-walk.log
cmp /tmp/b28-walk.log extensions/walk/records/coefficients.log
~~~

The verifier evaluates the recurrence at a single integer $B=2^b$ large enough to recover every coefficient. For a bit string $x$ of weight $h$, the diagonal of $M$ is $8N-4h+(6N-4h)t$. The flip of $j$ and $j+1$ has weight $2t+4x_{j-1}$, with $x_{-1}=0$ and the last flip affecting only the last bit. These polynomials are entrywise nonnegative in their coefficients. At $t=1$ each row sum is at most $20N$. Both starting vectors have entries in $\{0,1\}$. Hence the sum of the absolute coefficients of $F_{n,m}$ is bounded by

$$
N 2^n (20N)^{2m}.
$$

The radix exceeds twice this bound. Each coefficient is therefore determined uniquely as a balanced digit. The script requires every digit to lie in the positive part of the allowed range and the final quotient to vanish. A negative coefficient would give a residue exceeding half the radix at the first such digit. It also compares three direct evaluations at $0,1,-2$ using two applications of the charge per step. The recorded SHA-256 digest uses decimal ASCII in increasing degree order with a line feed after every coefficient.
