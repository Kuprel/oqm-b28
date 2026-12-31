# One integer comparison at each ring size detects zero density

[Main theorems](CentralTest.lean) · [Pass at zero](CentralHigh.lean) · [Energy bound](CentralEnergy.lean) · [Audit](CentralAudit.lean) · [Independent replay](records/replay.log)

Take $11/24\le\alpha\le1/2$. This includes the entire open part of the [single-transition question](https://openquantumproblems.com/p/B28). For each ring size $N\ge3$ put

$$
k=N^2,\qquad x=1-2\alpha,\qquad j=\lfloor(2k+1)x\rfloor.
$$

Use the [odd-occupation walk](../survival/README.md) with free endpoints. Write $c_{k,j}$ for its number of paths of length $k$ with exactly $j$ marked steps. The size passes at $\alpha$ if

$$
2^{32N}c_{k,j}\ \ge\ N^k\binom{2k}{j}.
$$

Lean proves the following equivalence.

$$
e(\alpha)=0
\quad\Longleftrightarrow\quad
\text{every size passes}
\quad\Longleftrightarrow\quad
\text{arbitrarily large sizes pass}.
$$

A single failure proves $e(\alpha)>0$. A single pass gives $Ne(\alpha)<13$. For rational $\alpha$ even the index can be found by integer division. The index is specified in advance, so there is no search over path counts.

For a zero at $\alpha$, it would suffice to show that all indices from $0$ to $j$ pass on arbitrarily large rings. Then the density would vanish on $[\alpha,1/2]$. This last implication is formalized as `passing_interval`. The hypothesis remains open. The test has considerable slack on small rings. In fact every admissible index $j\le27N$ passes by an elementary bound.

## Separating two kinds of marks

At each site one marked move has the same action as the ordinary move. At an empty site fix one of the two labelled stays as that copy. The remaining marked choices there are a flip and the other stay. Call these extra moves. An occupied site has no extra move.

Let $a_i$ count paths with exactly $i$ extra moves and all other moves ordinary. On each such path any subset of the other $k-i$ moves can be replaced by marked copies. This gives the [polynomial identity](CentralCopies.lean)

$$
P_k(s)=\sum_{j=0}^k c_{k,j}s^j=\sum_{i=0}^k a_i s^i(1+s)^{k-i}.
$$

Put $s=x/(1-x)$. The normalized sum and the contribution of one mark count are

$$
Z(x)=\frac{P_k(s)}{[N(1+s)^2]^k}=\sum_{i=0}^k w_i(x),
\quad w_i(x)=\frac{a_i}{N^k}x^i(1-x)^k,
\quad m_j(x)=\frac{c_{k,j}}{N^k}x^j(1-x)^{2k-j}.
$$

Writing $B_{m,r}(x)=\binom mr x^r(1-x)^{m-r}$, the [copy contribution](CentralPrescribe.lean) satisfies

$$
m_j(x)\ge w_i(x) B_{k-i,j-i}(x)\qquad (i\le j).
$$

## Why a zero passes

The [index bound](CentralIndex.lean) gives $5j\le k$. For $j\le27N$, copying ordinary moves yields $c_{k,j}\ge N^k\binom{k}{j}$. The [elementary comparison](CentralSmall.lean) is

$$
\frac{\binom{2k}{j}}{\binom{k}{j}}\le(9/4)^j\le2^{32N}.
$$

Now suppose $j>27N$, so $x>0$. At a zero the [surface estimate](../surface/README.md) and the walk bounds give $Z(x)\ge2^{-N}$. As $k+1\le4^N$, [some piece](CentralMass.lean) has $w_i(x)\ge8^{-N}$. For every $0\le y<1$ we have $w_i(y)\le Z(y)\le2^N$. Thus $w_i(y)/w_i(x)\le16^N<\exp(3N)$.

1. **There is room for the copies.** If $i>j$ then $i\ge2kx$. Changing $x$ to $3x/2$ would give a [logarithmic gain](CentralCut.lean) of at least $2i/5-4kx/7\ge4i/35>3N$. Hence $i\le j$.
2. **The required number of copies is near its mean.** Set $B=(2k+1)x$ and $d=i-(k+i)x$. On the interval between $x$ and $p=i/(k+i)$, [the function](CentralPeak.lean)

   $$
   t^i(1-t)^k\exp\left(\frac{(i-(k+i)t)^2}{2B}\right)
   $$

   is largest at $p$. Its derivative in the interior has the sign of $(i-(k+i)t)(1-(k+i)t(1-t)/B)$, and the second factor is nonnegative. Comparing at $p$ and $x$ gives [$d^2\le 6NB$](CentralLocation.lean). Write $b=j-2kx$, so $|b|\le1$. With $m=k-i$ and $r=j-i$, the [rounding bound](CentralCost.lean) is

   $$
   (r-mx)^2=(b-d)^2\le(21/20)d^2+21\le18Nmx(1-x).
   $$

3. **The copies retain enough weight.** At $r/m$ the index $r$ is a [mode](CentralBinomial.lean), so $B_{m,r}(r/m)\ge1/(m+1)$. Applying $u\le\exp(u-1)$ to each factor [bounds the ratio](CentralReverse.lean) by $\exp((r-mx)^2/(mx(1-x)))$, including $r=0$. Thus $B_{m,r}(x)\ge\exp(-18N)/(k+1)\ge2^{-29N}$.

This proves $m_j(x)\ge2^{-32N}$. Since $B_{2k,j}(x)\le1$, the integer comparison follows.

## What a pass proves

The chosen index is a mode for $2k$ trials. A pass therefore implies

$$
Z(x)\ge m_j(x)\ge 2^{-32N}B_{2k,j}(x)\ge 2^{-32N}/(2k+1)\ge2^{-34N}.
$$

For $0<x\le1/12$, let $E_N$ be the total periodic ground energy and $\rho=1-2E_N/N$. The walk gives $Z(x)\le2^N\rho^k$, so $1\le2^{35}\rho^N\le2^{35}\exp(-2E_N)$. Consequently $2E_N\le35\log 2<49/2$. The estimate $|E_N-Ne(\alpha)|\le\sqrt2\alpha\le3/4$ gives $Ne(\alpha)<13$. At $x=0$ the energy density vanishes exactly. Nonnegativity now gives the conclusion whenever unbounded sizes pass.

## Verification

The Lean namespace is `Theory.KitaevPauli.Ring.Central` and $n=N-3$. The independent kernel replay covers 569 declarations across 41 modules, including 26 prerequisites. The axiom audit checks all 70 new theorems. No finite count table is used.

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/central/check.py
~~~
