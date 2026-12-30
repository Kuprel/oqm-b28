# Allowing a fall proportional to the energy

Let $p$ be the first zero of the periodic energy density $e$ on $[0,1/2]$. The question is whether $e$ vanishes throughout $[p,1/2]$. The results here give equivalent tests for this statement. Proving one of the tests at unbounded lengths remains open.

Put $t=1/\alpha-2$, $N=n+1$, $C=C_n(t)$ for the [one-pin charge](../splice/README.md) and $\Gamma=\partial_t C$. Write $f_n,\ell_n$ for the smallest and largest positive roots of the [two-pin determinant](../../Kitaev/Cut/Extremes.lean). As in the [energy response test](../descent/README.md), for unit vectors $u$ set

$$
Q_t(u)=\frac{\|Cu\|^2}{N},\qquad L_n(t)=\min_u Q_t(u),\qquad
R_t(u)=\frac{2\langle Cu,\Gamma u\rangle}{N}.
$$

The response $R_t(u)$ is the derivative of the trial energy with $u$ fixed. The density itself need only be continuous.

## Any fixed relative bound suffices

Fix any $K\ge0$. The following are equivalent.

1. There is a single transition.
2. For every positive rational $t$ and every $r>0$, there are arbitrarily large $n$ such that if $f_n<t<\ell_n$, some unit vector $u$ satisfies
   $$
   Q_t(u)\le L_n(t)+r,\qquad R_t(u)\ge -2K Q_t(u)-r .
   $$
3. For every positive rational $t$ there are arbitrarily large $n$ such that if $f_n<t<\ell_n$, each nonnegative normalized ground vector $u$ with $Cu=s u$ satisfies
   $$
   1\le s,\quad Ks<\sqrt N\quad\Longrightarrow\quad
   \langle u,\Gamma u\rangle\ge-Ks .
   $$

See [single_iff_checks](RelativeTrial.lean) and [single_iff_condition](RelativeTest.lean). Item 3 allows a negative term growing with the signed eigenvalue. When $Ks\ge\sqrt N$ the desired bound holds automatically since $\Gamma^2=NI$. A second sufficient test uses any **one fixed shift** $d>0$. In item 2 replace the response inequality with $\langle C_n(t)u,C_n(t+d)u\rangle\ge0$. This gives the bound with $K=1/d$ by linearity.

## Why any finite $K$ works

Suppose the density becomes positive again after $p$. Then the continuous limit

$$
L(t)=\lim_n L_n(t)=2(2+t)^2e(1/(2+t))
$$

is positive at some interior point and vanishes at the right endpoint $\lim_n\ell_n$. On that interval [maximize](RelativeDrop.lean) $\exp(32(K+1)t)L(t)$. The maximum occurs at a point $a$ with positive value before the endpoint. For $b>a$ sufficiently close, putting $k=4(K+1)L(b)$ gives

$$
0<b-a\le k,\qquad L(a)-L(b)\ge 8k(b-a)>0.
$$

The strict margin allows passage to finite lengths. Each trial energy is exactly quadratic in $t$. Applying the same quadratic on both sides of $b$ gives [a fixed interval](RelativeWindow.lean) $[b,c]$ of positive length and a fixed $r>0$ such that, for every sufficiently large $n$, the interval lies in $(f_n,\ell_n)$ and

$$
Q_t(u)\le L_n(t)+r \quad\Longrightarrow\quad
R_t(u)+2KQ_t(u)\le-2r
$$

for all unit vectors and all $t\in[b,c]$. For [signed ground vectors](RelativeGround.lean) this forces $s\ge r\sqrt N$, $Ks<\sqrt N$ and $\langle u,\Gamma u\rangle+Ks\le-r\sqrt N$. Both proposed tests must therefore fail, even after restricting the couplings to rationals. Conversely, a single transition gives item 2 with $K=0$ by the earlier result. In item 3 the [one-pin criterion](../splice/SpliceCriterion.lean) rules out $s\ge1$ inside the limiting zero interval, and above it the finite root intervals eventually miss $t$.

## A finite matrix certificate

The [cone argument](RelativeCone.lean) asks for a sufficient inequality on $\{u\ge0: Cu\ge0\}$. A finite certificate consists of three entrywise nonnegative matrices $A,B,E$ with

$$
CA+BC+CEC\le\Gamma+KC
$$

entry by entry. For $u,v$ in the cone, the three terms on the left have nonnegative pairings against $u$ and $v$ since $C$ is symmetric. Taking $u=v$ a ground vector proves the response inequality in item 3. This is a linear feasibility problem at each fixed $n,t,K$. The implication holds for all lengths. No assumption of feasibility at unbounded lengths enters the equivalences.

## Verification

From the project root run

~~~sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/relative/check.py
~~~

The [checker](check.py) rebuilds and replays 23 modules covering 206 declaration types. It checks the axiom lists for all 20 new theorems. See the [replay log](records/replay.log) and [axiom audit](records/axioms.txt).
