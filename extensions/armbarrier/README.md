# Choose the one-pin eigenvalue in advance

[First crossing](ArmBarrierFirst.lean) · [Line test](ArmBarrierLine.lean) · [Short interval](ArmBarrierEnding.lean) · [Slope bound](ArmBarrierStrip.lean) · [Bulk criterion](ArmBarrierTest.lean) · [Matrix test](ArmBarrierWitness.lean) · [Replay](records/replay.log)

Write $C_n(t)=D_n(t)+L_n$ for the [one-pin charge](../splice/README.md), $C_n(t)u=su$ for its positive unit ground vector, and $w=u^\top\Gamma_n u$ for $\Gamma_n=\partial_t C_n(t)$. The variable $t=1/\alpha-2$ lies in $0.098<t<0.174$ for the tests below.

## Two ways to finish the single-transition proof

Either of the following statements at arbitrarily large sizes would suffice.

* At **exactly** $s=1$, the slope $w$ is strictly positive.
* At **every** $1<s<1.001$, the slope $w$ is bounded below by some fixed real constant, independent of size.

The value $1$ can be replaced by any fixed $H\ge1/\sqrt2$ and the width $0.001$ by any fixed $\varepsilon>0$. Lean proves both implications. Whether either hypothesis holds at arbitrarily large sizes remains open.

The [previous reduction](../armdrop/README.md) located a steep descent at large $s$. This proof also forces a descent at a bounded value of our choosing.

## Why one level suffices

If there is a second transition, there are $a<b$ in the test interval with positive density at $a$ and zero density at $b$. For every sufficiently large $n$ we have $s_n(a)>H$ and $s_n(b)<1/\sqrt2$. Minimize $t$ over the closed set of pairs $(t,v)$ with $t\in[a,b]$, $\|v\|=1$ and $\|C_n(t)v\|^2\le H^2$. At this first point the ground value is exactly $H$. At every earlier parameter the same vector $u$ must satisfy

$$
    H^2-2xHw+(n+1)x^2>H^2,\qquad 0<x\le t-a .
$$

This implies $w\le0$. The argument also allows an affine level $H+Rt$, everywhere at least $1/\sqrt2$ on the test interval. It gives $w\le R$ at the corresponding crossing.

## Why any fixed lower bound suffices in a narrow interval

Take $d$ to be the first zero to the right of $a$. Fix $K>0$. Start at a point $y<d$ with positive density and $d-y<\varepsilon/K$. The line $H+K(d-t)$ lies between $H$ and $H+\varepsilon$ on $(y,d)$. For all sufficiently large sizes the charge starts above this line and finishes strictly below. The first crossing occurs strictly before $d$, with $H<s<H+\varepsilon$ and $w\le -K$. The constant $K$ was arbitrary.

## A matrix condition

For each $t,s$ in the indicated intervals one may choose any real matrix $X$. Put $Y=(C_n(t)-sI)X$. If

$$
    Y+Y^\top\le\Gamma_n+BI
$$

entrywise, then $w\ge-B$ since $u^\top Y=0$. No sign restriction on $X$ is needed. The [example near one](ArmBarrierWitness.lean) uses $1<s<1.001$.

## Reproduction

After building the base library and the dependencies through [Interval98](../interval98/README.md), run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/armbarrier/check.py
~~~

The checker audits 19 statements and replays 20 declarations in six new modules.
