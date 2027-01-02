# A return law that reverses its relative rate

[Reversal](ReboundRates.lean) · [Distribution](ReboundLoss.lean) · [Early step](ReboundEarly.lean) · [Late steps](ReboundLate.lean) · [Geometric estimate](ReboundGeometric.lean) · [Total variation](ReboundVariation.lean) · [Replay](records/replay.log)

Take $0<\alpha<1/2$, $s=(1-2\alpha)/(2\alpha)$ and $N=n+3$. Use the [normalized mass](../lightwalk/README.md) $m_j(s)$ and the [singleton return sum](../returns/README.md) $D_j(s)$. The quantity

$$
 \pi_j(s)=m_j(s)-m_{j+1}(s)=
 \frac{s^2 D_j(s)}{(N(1+s)^2)^{j+1}},\qquad j\ge0,
$$

is a strictly positive probability law. The return paths contributing to $D_j$ can visit singletons at intermediate steps.

## A monotonicity test that fails

For $0<t<s$ consider the relative rate

$$
 R_j=\left(\frac{\pi_j(s)}{\pi_j(t)}\right)^{1/(j+1)}.
$$

Lean proves [rebound](ReboundRates.lean). **If $e(\alpha)=0$, then on every sufficiently large ring some $j\ge1$ satisfies $R_{j+1}>R_j$.** The code states the comparison using integer powers. It makes no assumption on the energy at $t$.

Thus one cannot prove a single transition by showing that the relative rate always decreases with length. This result leaves open the desired comparison of tail probabilities at different weights.

In fact there are $0<b<1$ and a finite $L$ independent of $N$ such that on every sufficiently large ring,

* some $1\le j<L$ has $R_j<b$,
* arbitrarily large $j$ have $R_j>b$.

To see the first assertion, $m_1(s)=(1+2s)/(1+s)^2<m_1(t)$. By the [decay estimate](../lightwalk/LightWalkCompare.lean), we can take $L$ large and then $b$ close enough to one that $m_1(s)<b^L(m_1(t)-m_L(t))$ uniformly for large $N$. Sum the drops from 1 to $L-1$.

For the second assertion suppose $R_j\le b$ for all $j\ge k$. Summing from any $\ell\ge k$ gives $m_\ell(s)\le b^\ell$. But the [finite ground energy](../survival/SurvivalBounds.lean) gives $m_\ell(s)\ge \rho^\ell/2^{N-1}$ for $\rho=1-2E_N(\alpha)/N$. At a zero of the density, $\rho^N\ge1/8$, so $\rho>b$ for all sufficiently large $N$.

## Uniform approximation on arbitrary sets of times

Set $q=(s/(1+s))^2$. For every set $A$ of nonnegative integers Lean proves

$$
 \left|\sum_{j\in A}\pi_j(s)-\sum_{j\in A}q(1-q)^j\right|
 \le \frac{1}{1+Ns^2}.
$$

Indeed [keeping paths confined to singletons](ReboundSingleton.lean) gives the common lower bound $q(1-q-1/(N(1+s)^2))^j$ for the two probabilities. This geometric sequence sums to $1-1/(1+Ns^2)$. Both remaining nonnegative sequences have the same small total mass. The uniform approximation controls absolute errors and allows a large relative change far out in the tail.

## Verification

The [audit](ReboundAudit.lean) covers 29 statements. The kernel replay verifies 57 declarations in seven new modules. From the project root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/rebound/check.py
~~~
