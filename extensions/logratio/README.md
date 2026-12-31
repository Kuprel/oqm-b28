# Local amplitude ratios for the positive cut ground vector

[Main results](LogRatioGood.lean) · [Minimum argument](LogRatioMinimum.lean) · [Jump rates](LogRatioRates.lean) · [Replay record](records/replay.log)

Let $u$ be a positive unit ground vector of $D_n(t)^2$, with $D_n(t)u=su$. On the $n$ free bits, $E_i$ flips bits $i$ and $i+1$ if both exist. The last move $E_{n-1}$ flips just the last bit. For $0<c\le t\le1$, all $0\le i<n$ and every configuration $x$, Lean proves

$$
 C^{-1} \le \frac{u(E_i x)}{u(x)} \le C,\qquad
 C=\exp\left(35\left(1-\frac{\log c}{3}\right)\right).
$$

The upper estimate is [one_flip_uniform](LogRatioGood.lean). Applying it at $E_i x$ gives the other direction since $E_i^2=I$. For $1/8\le t\le1$, [one_flip_large](LogRatioGood.lean) gives $C=e^{35}$. The constants are large. Their useful feature is independence of the length, the configuration, the site and the signed energy $s$. The result controls one adjacent pair flip. It does not give a constant independent of distance for an arbitrary single-bit flip.

## The equation on the cube

The [row formula](LogRatioSquare.lean) rewrites the eigenvalue equation as

$$
 \sum_{j<n} w_j(x) u(E_j x) = V(x) u(x),\qquad
 w_0=t,\quad w_j=t+2x_{j-1}\quad(j>0).
$$

Here $V$ is the diagonal of $D_n(t)^2/2$ minus $s^2/2$. The [cost calculation](LogRatioChain.lean) gives $V(E_i x)-V(x)\le8$. The [flips commute](LogRatioEdges.lean) and changing $x$ to $E_i x$ can change only $w_{i+1}$ and $w_{i+2}$.

Choose $z\ge1$ with $t+2\le t e^{3z}$. In particular $2e^{-3z}\le w_j\le3$. Define $a_i(x)=\log(u(E_i x)/u(x))$, $q_i=w_i e^{a_i}$ and

$$
 Lf(x)=\sum_{j<n}q_j(x)(f(E_j x)-f(x)).
$$

Use $q_j=0$ for $j\ge n$. We have $\sum_j q_j=V$.

## Why the bound is independent of length

For $j\ne i$, use commutation and $\log y\le y-1$ to obtain

$$
 q_j(x)(a_i(E_j x)-a_i(x))
 \le q_j(E_i x)-q_j(x)+q_j(x)\log\frac{w_j(x)}{w_j(E_i x)}.
$$

For $j=i$ the left side equals $-2a_i q_i$. The [scalar estimate](LogRatioScalar.lean) with $\lambda=4e^{21z/2}$ bounds this by

$$
 q_i(E_i x)-q_i(x)+\lambda(a_i+15z)-21z q_i-8.
$$

This uses $a_i(E_i x)=-a_i(x)$ and $w_i(E_i x)=w_i(x)$. Summation and the diagonal cost bound give the [drift estimate](LogRatioEstimate.lean)

$$
 La_i \le \lambda(a_i+15z)-21z q_i+3z(q_{i+1}+q_{i+2}).
$$

Set $F_j=0$ beyond the right end and define $F_i=a_i+(F_{i+1}+F_{i+2})/7$ going backwards. The two terms in the last parenthesis in the drift estimate cancel against the negative rate terms for the next two sites. Thus

$$
 LF_i\le\lambda(F_i+21z)-21zq_i.
$$

At a minimum $LF_i\ge0$, so $F_i\ge-21z$ everywhere. If both successors are bounded above by $49z$, this gives $a_i\ge-35z$. Evaluating at the flipped point also gives $a_i\le35z$, whence $F_i\le49z$. This closes the backward induction. Taking $z=1-\log(c)/3$ or, for $t\ge1/8$, $z=1$, proves the estimates.

## Verification

The [audit](LogRatioAudit.lean) checks all 56 theorems. The [kernel replay](records/replay.log) checks 147 declarations across 8 modules. From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/logratio/check.py
~~~
