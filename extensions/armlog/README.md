# A logarithmic allowance and comparison with shorter chains

[Exponential curve](ArmLogCurve.lean) · [Finite window](ArmLogWindow.lean) · [All windows](ArmLogAll.lean) · [Powers](ArmLogPower.lean) · [Two sections](ArmLogPair.lean) · [Records](ArmLogRecord.lean) · [Descent](ArmLogDescent.lean) · [Kernel replay](records/replay.log)

Let $C_n(t)$ be the [one-pin charge](../splice/README.md) on $n$ free bits, with $N=n+1$, $0.098<t<0.174$ and $G_n=\partial_t C_n$. For a positive unit ground state $u$ of its square write $C_n u=su$, $w=u^\top G_n u$ and $R=-w/s$. We have $s>0$.

## Sufficient estimate

Fix **any** $0\le x<y<1/2$ and $K>0$. It would suffice to show, at arbitrarily large lengths and for every parameter in the indicated band,

$$
   N^x<s<N^y \quad\Longrightarrow\quad R\le K\log N .
$$

The [earlier estimate](../armdrop/README.md) used a constant bound on $R$ at all sufficiently high levels. Here, for example, one may test only $N^{1/4}<s<N^{1/3}$.

## What comparison with shorter chains would suffice

For the same height interval take any constants $B$ and $K>0$. When $n$ is sufficiently large and $R>B$, it suffices to produce a shorter chain with $M=m+1<N$, at any coupling $b$ in the same band, with signed value $r$ and relative slope $R'$ satisfying

$$
    M^x<r<M^y,\qquad R\le R'+K\log(N/M).
$$

If $M\le N/2$, one may therefore lose a fixed amount at each step. Conversely a second transition would force arbitrarily large $n$ with $R>B$ violating this comparison against **every** shorter chain and every admissible parameter. The proof takes the first length violating a large constant plus a logarithmic bound. The constant can be made arbitrarily large because the signed value is at least one in these intervals and $|w|\le\sqrt{N}$.

## How the slope arises

Re-entry would supply arbitrarily close $a<b$ in the band with positive bulk density at $a$ and zero density at $b$. Fix $K>0$ and choose $K(b-a)<1$. For some $c>0$ and every sufficiently large $n$, the signed value exceeds $c\sqrt{N}$ at $a$ and is strictly below $1/\sqrt{2}$ at $b$. Simultaneously for every pair of heights

$$
  1/\sqrt{2}\le L<U\le c\sqrt N,
$$

there would be $a<t<b$ with $L<s<U$ and $R\ge K\log(U/L)$. The first contact from above with the curve

$$
   L\exp\!\big(K\log(U/L)(b-t)\big)
$$

forces this slope by the quadratic trial formula. This proof uses a fixed vector at contact and a one-sided limit. It requires no uniform spectral gap. Taking $L=N^x,U=N^y$ and rescaling $K$ gives the stated criterion.

## Two parity sections

For the [mixed comparison](../armpair/README.md) on $n$ bits set $N=n+2$, the site count of the longer chain. For any $0<x<1/2$ and $K>0$, it suffices to show

$$
  u^\top G_n v\ \ge\ -K\log N\,u^\top C_n v
$$

at arbitrarily large lengths and all parameters in the band for all $u,v$ each satisfying $z>0$, $C_n z\ge0$, and $C_n^2z>(N^{2x}-5)z$ entrywise. The matrix certificate from the mixed comparison applies with these parameters.

These results leave the actual slope or descent estimate open.

## Reproduction

With the base library and dependencies through [Interval98](../interval98/README.md) built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/armlog/check.py
~~~

The checker audits 24 statements and replays 33 declarations across seven new modules.
