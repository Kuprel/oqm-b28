# A slope test with linear error at a large one-pin eigenvalue

[Finite minimum](ArmDropMinimum.lean) · [Slope](ArmDropSlope.lean) · [Size](ArmDropForce.lean) · [Scaling](ArmDropLimit.lean) · [Single-transition test](ArmDropTest.lean) · [Matrix test](ArmDropMatrix.lean) · [Replay](records/replay.log)

On $n$ free bits put $N=n+1$, $C_n(t)=D_n(t)+L_n$ and $\Gamma_n=\partial_t C_n(t)$. For $t>0$ the [one-pin operator](../splice/README.md) has a positive unit ground vector $u$ of its square, with $C_n(t)u=su$ and $s>0$. Write $w=u^\top\Gamma_n u$.

## What a second transition would force

If the bulk density is positive somewhere between its first zero and $1/2$, then for **each** $K\ge1$ there is $c>0$ such that **every sufficiently large** $n$ has a parameter $0.098<t<0.174$ with

$$
    s>c\sqrt N,\qquad w<-Ks.
$$

Both bounds hold at the same parameter. The parameter may depend on $n$ and $K$. The constant $c$ may depend on $K$.

In particular, fix any real $K,B,H$. To prove a single transition it suffices to establish

$$
    s>H\quad\Longrightarrow\quad w\ge-Ks-B
$$

for all parameters in the open interval at arbitrarily large sizes. The theorem `single_scaled` allows the threshold itself to be a small multiple of $\sqrt N$, provided the bound holds for every positive multiple at arbitrarily large sizes. These are sufficient conditions. The estimate on $w$ at unbounded sizes remains open.

## Proof

Use $t=1/\alpha-2$. A return to positive density gives $0.098<a<b<0.174$ with positive bulk density at $a$ and zero density at $b$. For fixed $K\ge1$ minimize

$$
    e^{2Kt}\big(\|C_n(t)v\|^2+cN\big)
$$

over the compact product of $[a,b]$ and the unit sphere. The [scaling law](../splice/SpliceSignal.lean) for $s/\sqrt{N}$ has a positive limit at $a$ and zero limit at $b$. Thus a sufficiently small fixed $c>0$ makes the cost at $b$ strictly smaller than at $a$ for all large $n$, using the best vector at each endpoint.

At the minimizing parameter $t>a$ take a positive ground vector $u$. The [exact trial formula](ArmDropTrial.lean) is

$$
    \|C_n(t-x)u\|^2=s^2-2xsw+Nx^2.
$$

For $0<x\le t-a$ the minimum and $e^{2Kx}\ge1+2Kx$ give $2(sw+K(s^2+cN))\le xN$. Taking arbitrarily small $x$ proves $sw+K(s^2+cN)\le0$. Since $\Gamma_n^2=NI$, we have $|w|\le\sqrt N$. Both conclusions follow. This proof uses only a fixed trial vector at the minimum and needs no derivative of the ground vector.

## Matrix version

Take $X$ with $X+X^\top$ entrywise nonnegative. Its skew part is unrestricted. Set $Y=(C_n(t)-HI)X$. An entrywise inequality

$$
 Y+Y^\top\le\Gamma_n+K C_n(t)+BI
$$

implies $w+Ks+B\ge 2(s-H)u^\top Xu\ge0$ whenever $s\ge H$. Unlike the [two-coupling test](../conetest/README.md), this test permits a different matrix at each parameter.

## Reproduction

With the base library and the dependencies through [Interval98](../interval98/README.md) built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/armdrop/check.py
~~~

The checker audits 34 statements and replays 54 declarations in eight new modules.
