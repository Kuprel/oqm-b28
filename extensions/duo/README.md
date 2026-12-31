# The two directions of a marked step

[Modified charge](DuoCharge.lean) · [Exchange](DuoExchange.lean) · [Polynomial identity](DuoIdentity.lean) · [Count bound](DuoStrict.lean) · [Covariance](DuoEnergy.lean) · [Interval test](DuoTest.lean) · [Replay](records/replay.log)

Let $p$ be the first zero of the periodic energy density. In the [marked walk](../survival/README.md), separate the [two directions](../voter/README.md) of a marked move. Denote their counts by $I,J$. Give each path weight $x^I y^J$, with all initial and final states allowed, and divide by the total weight to get a probability distribution. Put $s=(1-2p)/(2p)$.

For any $p<\beta<1/2$ put $t=(1-2\beta)/(2\beta)$. For **each** $N=n+3$ take $k=N^2$ steps. Lean proves that [some pair of positive weights](DuoEnergy.lean) with $t<x<s$ and $0<y<s$ satisfies

$$
 2N(Ne(\beta)-1) < (s^2-t^2)\frac{\operatorname{Cov}_{x,y}(I,J)}{xy}.
$$

In particular, if the density becomes positive again, the right side must exceed $k e(\beta)$ at some weights on **every sufficiently large ring**. An upper bound of $o(k)$ on the covariance divided by $xy$, uniform on these weights along a subsequence for each $\beta$, would prove a single transition. The subsequence can depend on $\beta$. Proving this upper bound remains open.

## A two-variable identity

Use odd sets of occupied sites. Each step chooses a site $i$ on the ring.

| Step | If $i$ is occupied | If $i$ is empty |
| --- | --- | --- |
| Ordinary $A$ | Flip $i+1,i+2$ | Stay |
| Forward $T$ | Flip $i,i+1$ | Stay |
| Reverse $T^\top$ | No choices | Stay or flip $i,i+1$ |

Let $W(x,y)=A+xT+yT^\top$, let $h$ be the column of ones and $q$ the indicator of singleton states. Put $P_k=h^\top W^k h$, $D_k=q^\top W^k q$ and $M=2^{N-1}$. Reversing paths interchanges the variables. Over $\mathbb N[X,Y]$ [the identity](DuoIdentity.lean) is

$$
 N(1+X)(1+Y) P_k(X,Y)=
 P_{k+1}(X,Y)+MXYD_k(Y,X).
$$

The [old balance](../returns/README.md) follows on setting $X=Y$. The new identity allows the two directions to have arbitrarily different weights, including zero.

Here is a proof. For $x,y\ge0$ set $l=2+x+y$, $\alpha=1/l$, $G=i\sum_j\gamma_j$ in the Majorana notation of B28. Use the modified charge $B=lQ(\alpha)+(x-y)G$. Its adjoint swaps $x$ and $y$. Since $G^2=-NI$ and the anticommutator of $G$ with $Q(\alpha)$ is $-2\alpha\sum_j\beta_j\beta_{j+1}$, we have

$$
 B^2=l^2Q(\alpha)^2-2(x-y)\sum_j\beta_j\beta_{j+1}-N(x-y)^2 I.
$$

In the odd sector with the alternating gauge, the [sum of adjacent products](DuoFlux.lean) acts by $T-T^\top$. Thus $N(1+x)(1+y)I-B^2/4$ acts by $W(x,y)$. The [reflected transform](../single/RingTransform.lean) $U$ satisfies $U^2=MI$. It commutes with $Q(\alpha)$ and [anticommutes with $G$](DuoReflect.lean). The operator $B^*U$ therefore exchanges the walks at $(x,y)$ and $(y,x)$. On the vacuum, $B$ gives $2x$ times the lifted singleton column, and $B^*$ gives $2y$ times that column. Taking the vacuum row after the exchange gives the displayed balance for nonnegative real weights. Applying the infinite-set polynomial identity twice gives every coefficient.

## An unconditional bound on the counts

Write $c_{ij}=[X^iY^j]P_k$ and $b_{ij}=MN^k\binom{k}{i}\binom{k}{j}$. The first row and column of $c$ agree with $b$. For $k>0$ and $1\le i,j\le k$ the [deficit bound](DuoStrict.lean) gives

$$
 b_{ij}-c_{ij}\ \ge\ MN^k\binom{k-1}{i-1}\binom{k-1}{j-1}
 =\frac{ij}{k^2}b_{ij}.
$$

Indeed, iterating the balance expresses the entire deficit as $XY$ times a polynomial with nonnegative coefficients. The first subtraction, using $D_0=N$, alone gives this bound after $k$ steps.

## Why the covariance appears

Let $F(x,y)=\log P_k(x,y)-\log P_k(x,0)-\log P_k(y,0)$. The [mixed partial derivative](DuoDeriv.lean) is $\operatorname{Cov}(I,J)/(xy)$ for $x,y>0$. The function is symmetric and constant along each axis. Apply the mean value theorem on $[t,s]$ with second argument fixed at $s$, then to the first derivative in the second argument on $[0,s]$. Repeat with $t$ in place of the fixed $s$. The [larger of the two mixed partials](DuoRectangle.lean) bounds $F(s,s)-F(t,t)$ after multiplication by $(s-t)(s+t)$.

On the diagonal $F$ differs by a constant from the logarithm of $P_k(s,s)/[N(1+s)^2]^k$. At zero density and length $N^2$ this logarithm is at least $-N\log 2$. At the second coupling it is at most $N(\log 2-2E_N(\beta))$. The [finite ring estimate](../tilt/TiltError.lean) $|E_N-Ne|\le1/4$ and $2\log 2+1/2<2$ give the stated strict inequality.

## Verification

The [audit](DuoAudit.lean) covers all 96 new theorems. The [kernel replay](records/replay.log) verifies 847 declarations across 62 modules. From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/duo/check.py
~~~
