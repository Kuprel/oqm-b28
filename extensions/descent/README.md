# What a second transition would force at finite length

Let $p$ be the first zero of the periodic energy density $e(\alpha)$ on $[0,1/2]$. A single transition means $e=0$ on $[p,1/2]$. We give an equivalent test using rational parameters and finite cuts. The test remains to be proved for the chain.

Use $t=1/\alpha-2$, $N=n+1$ and the [one-pin charge](../splice/README.md) $C_n(t)$. The [direction](../localize/CutDirection.lean) $\Gamma_n$ is the coefficient of $t$ in $C_n(t)$ and satisfies $\Gamma_n^2=N I$. For a real unit vector $u$ write

$$
Q_t(u)=\frac{\|C_n(t)u\|^2}{N},\qquad
L_n(t)=\min_{\|u\|=1} Q_t(u),\qquad
R_t(u)=\frac{2\langle C_n(t)u,\Gamma_n u\rangle}{N}.
$$

Here $R_t(u)$ measures the response to changing $t$ with the vector held fixed. Denote by $f_n$ and $\ell_n$ the least and greatest positive roots of the [two-pin determinant](../../Kitaev/Cut/Extremes.lean).

## An equivalent test

[Theorem single_iff_tests](FallTest.lean) says that a single transition is equivalent to the following statement.

For every rational $t>0$ and every tolerance $r>0$, there are arbitrarily large $n$ for which at least one of the following holds.

* $t$ lies outside the open interval $(f_n,\ell_n)$.
* There is a real unit vector $u$ with $Q_t(u)\le L_n(t)+r$ and $R_t(u)\ge-r$.

The lengths may depend on $t$ and $r$. Each finite test concerns a single coupling.

## A necessary consequence of more than one transition

[Theorem negative_window](FallTest.lean) gives a uniform obstruction. If the density returns to a positive value after its first zero, there are **fixed** $b<c$ and $k,r>0$ such that for **every sufficiently large** $n$,

$$
f_n<b<c<\ell_n,\qquad
Q_t(u)\le L_n(t)+r\ \Longrightarrow\ R_t(u)\le-2k
$$

for all $t\in[b,c]$ and all unit vectors $u$. In particular, every normalized nonnegative ground vector $v$ of $C_n(t)^2$ satisfies

$$
\langle v,\Gamma_n v\rangle\le-k\sqrt{N}.
$$

This last estimate is [direction_window](FallSign.lean). Thus, to prove a single transition, it would suffice to bound this expectation from below by $-K(t)$ at arbitrarily large lengths for each positive rational $t$ between the two extreme roots. A uniform constant in $t$ is unnecessary.

## Why the interval persists

For each fixed $t>0$, the [energy lemma](FallEnergy.lean) gives $L_n(t)\to L(t)=2(2+t)^2e(1/(2+t))$. The same module proves the exact identity

$$
Q_x(u)=Q_y(u)+(x-y)R_y(u)+(x-y)^2.
$$

1. If the single-transition statement fails, $L$ is positive somewhere between $\lim f_n$ and $\lim\ell_n$, and zero at the latter endpoint. By [bisection](FallPair.lean) one can find $a<b$ in that range and $k>0$ with $b-a\le k$ and $L(a)-L(b)\ge8k(b-a)$.
2. For large $n$, $L_n(a)-L_n(b)\ge7k(b-a)$. Testing at $a$ with a ground vector at $b$ gives response at most $-6k$. Since $R_b(u)^2\le4Q_b(u)$, this also gives $L(b)\ge9k^2$ and puts $b$ strictly below $\lim\ell_n$.
3. Evaluate the same ground vector at $t\in[b,b+k]$ to bound $L_n(t)$ from above. Evaluate a trial at $t$ back at $a$. [Combining the two estimates](FallWindow.lean) gives $R_t(u)\le-2k$ whenever the trial has excess cost at most $k(b-a)$. Shorten the interval so its right endpoint is below $\lim\ell_n$.
4. The vacuum trial gives $L_n(t)\le t^2$. For the positive signed ground eigenvalue $s$ this means $s\le\sqrt{N}$ on the interval. Substituting $C_n(t)v=sv$ gives the direction estimate.
5. Conversely, under a single transition, for $0<t\le\lim\ell_n$ we have $L_n(t)\to0$. Ground vectors then pass the trial test by $R_t^2\le4L_n(t)$. For $t>\lim\ell_n$ the first alternative holds eventually. A rational point inside any obstruction interval rules out the test for small $r$.

Only pointwise convergence at fixed parameters enters the argument. No smoothness assumption on the density is used.

## Reproduction

Run from the project root.

~~~sh
nice -n 19 lake build Kitaev.Cut.Transitions
nice -n 19 lake env python3 -B extensions/descent/check.py
~~~

The [checker](check.py) rebuilds 17 modules, replays them in the kernel and checks all 25 theorem axiom lists in this extension. See the [replay record](records/replay.log) and [axiom audit](records/axioms.txt).
