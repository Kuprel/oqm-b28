# A summability test for zero energy density

Let $t=1/\alpha-2>0$. Let $\chi_n(t)$ be the [right derivative of the first bond](../susceptibility/README.md) when one adds a bit on the left of a tail with $n+1$ free bits. Write $Z_n(t)=1-\chi_n(t)$, so $0\le Z_n\le1$. Let $F_n(t)$ be the smallest eigenvalue of the [one-pin squared charge](../splice/README.md) on $n$ free bits.

## A finite estimate and an infinite series

For $t\ge1/8$ and any block of $m$ successive lengths, [the block estimate](AmplifiedSeries.lean) gives

$$
\sum_{i=0}^{m-1}\left(\frac{Z_{n+i}(t)}{20}\right)^{26}
\le F_{n+m}(t)-F_n(t)
\le 2m(2+t)^2 e(\alpha)+2+2\sqrt{2}(2+t).
$$

At zero density $F_m<1/2$ at every length and $F_0=t^2$. In particular

$$
\sum_{n=0}^{\infty}\left(\frac{Z_n(t)}{20}\right)^{26}
\le \tfrac12-t^2.
$$

At positive density the [first-bond gap](../propagate/README.md) forces $Z_n$ to be bounded away from zero for every sufficiently large $n$. Hence for $t\ge1/8$ we have

$$
e(\alpha)=0\quad\Longleftrightarrow\quad
\sum_{n=0}^{\infty}Z_n(t)^{26}<\infty .
$$

For $0<t<1/8$ the equivalence holds with a [coupling-dependent exponent](AmplifiedHarmonic.lean) in place of $26$.

## Proof of the estimate

Fix the length and write $C=C_{n+1}(t)$, $Cu=su$ with $u$ the nonnegative unit ground vector of $C^2$ and $s>0$. Let $T$ flip the first bit and let $J$ flip the first pair, using $J=T$ for one bit. Write $g=1+t$. We use the identities

$$
M=C^2-s^2 I+4gI-4J,\quad w=M^{-1}u,\quad Z_n=4s\langle Tu,w\rangle,
$$

$$
D_n=t-B_n(t,t)=s\langle Tu,u\rangle,\qquad D_n^2\le F_{n+1}-F_n
$$

from the [derivative calculation](../susceptibility/README.md) and the [first-bond estimate](../boundary/README.md). The goal is to control $Z_n$ by $D_n$ uniformly in both length and $s$.

Choose $0<a<1+2t$. Set $h=2+a/2$, $d=a(2+t+a/4)$ and $\mu=1+2t-a$. Increasing the coefficient of the first bit by one gives $C^2-s^2I+(2t+1)I-2J\succeq0$. Since $J\preceq I$, the [modified matrix](AmplifiedMass.lean) satisfies

$$
M_a=M-aJ=(C+hT)^2-(s^2+d)I\succeq\mu I .
$$

Both $w_a=M_a^{-1}u$ and $v_a=M_a^{-1}hTu$ are entrywise nonnegative. The [pairing identity](AmplifiedPair.lean) reads

$$
2hs\langle Tu,w_a\rangle+h\langle Tu,v_a\rangle=1+d\langle u,w_a\rangle .
$$

Thus $4s\langle Tu,w_a\rangle\le A=2(1+d/\mu)/h$. This bound is independent of the ground energy.

Set $L=2t+4$, $P=M+LJ$, $q=L/(L+a)$, $R=L/(2t)$, $K_0=0$ and $K_{k+1}=1/(4g)+RK_k$. The matrix $P$ satisfies a maximum principle and

$$
Pu=4gu+2tJu,\qquad Pw=u+LJw,\qquad Pw_a=u+(L+a)Jw_a.
$$

Starting with $w\le w_a$, [induction](AmplifiedOrder.lean) gives

$$
w\le K_k u+q^k w_a,\qquad Z_n\le4K_kD_n+Aq^k.
$$

For $A_*\ge A$ and $Rq^m\le1$, put $z=Z_n/(1+A_*)$. If $z>0$ choose $k$ such that $q^{k+1}<z\le q^k$. The last estimate at $k+1$ gives $z\le4K_{k+1}D_n\le R^kD_n$. Multiplication by $z^m$ gives [the power bound](AmplifiedPower.lean) $z^{m+1}\le D_n$.

The choice $a=1+17t/16$ works for every positive $t$. If $t\ge1/8$, [explicit bounds](AmplifiedConstants.lean) give $A\le19$, $R\le17$, $q\le544/689$ and $Rq^{12}\le1$. Squaring and summing the power bound gives the stated estimate by telescoping. Below $1/8$ we use $p(t)=2(m+1)$ for the least natural $m$ with $Rq^m\le1$. Above or at $1/8$ set $p(t)=26$.

## What would prove a single transition

Fix any $d>0$. Consider $a<b$ in the [limiting cut-root interval](../descent/README.md) with $\mathrm{rootLimit}<a<b\le\mathrm{lastLimit}$ and $b-a<d$. Set $p=p(b)$. It would suffice for each such pair to find $K\ge0$ with

$$
Z_n(a)^p\le K(n+1) Z_n(b)^p
$$

for all sufficiently large $n$. This comparison is **open**.

The [equivalent condition](AmplifiedTransition.lean) allows slack and a subset of lengths. For each pair and every $x>0$, there must be some $K\ge0$ such that the lengths satisfying

$$
Z_n(a)^p\le x+K(n+1) Z_n(b)^p
$$

have divergent sum of $1/(n+1)$. Indeed, if the density vanishes throughout the interval then $K=0$ works eventually. A failure of the single-transition conjecture would give a pair with positive density at $a$ and zero density at $b$. Then the left side would eventually exceed $2x$ for some $x>0$, and summability at $b$ would force a finite sum of reciprocals on every such set of lengths.

## Reproduction

From the project root run

~~~sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/amplified/check.py
~~~

The [checker](check.py) builds and replays 65 modules with 817 declaration types, then checks the axiom lists of 60 new theorems. See the [kernel record](records/replay.log) and the [axiom audit](records/axioms.txt).
