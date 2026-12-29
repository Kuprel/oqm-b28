# A fourth-order criterion through 2,242 sites

[Crossing argument](Quartic.lean) · [Finite theorem](Step047.lean) · [Exact arithmetic](../../verification/lean438/Step047Exact.log) · [Axiom audit](../../verification/lean438/Step047.log) · [Kernel replay](../../verification/lean438/Step047Replay.log)

For the signed charge on $n$ bits and $N=n+1$ sites, the new estimate is

$$
D_n(b)^2\succeq\frac{1}{33000} I,\qquad
1\le N\le2242,\qquad 0.12434\le b\le0.12766 .
$$

At $b=0.12766$, the [conditional theorem](Step047.lean) reduces the strict
target $p<0.47$ to this inequality for **every $N\ge2243$**. The
conclusion would be $p\le50000/106383$. The uniform inequality at longer lengths remains open.

## The two block equations

For $0<e<1$ let $D=D_n(e)$, let $T$ be the boundary flip and let
$DT+TD=2(eI-J)$ with $J\preceq I$. The [one-site interpolation](../../Kitaev/Cut/Site.lean)
replaces the two off-diagonal blocks $eI$ of the enlarged charge by
$uI=teI$ with $0\le t\le1$. At a kernel vector $(x,y)$,

$$
Dx=-uy,\qquad Dy+2Ty=ux .
$$

Put $X=\|x\|^2$ and $Y=\|y\|^2$. Taking the inner product of the second
equation with $x$ and then with $Ty$ gives

$$
2\langle x,Ty\rangle=u(X+Y),\qquad
u\langle x,Ty\rangle=(2+e)Y-\langle y,Jy\rangle\ge(1+e)Y.
$$

Consequently $L Y\le u^2 X$ with $L=2(1+e)-e^2$. This is the
improvement over the [cubic argument](../../Kitaev/Cut/Crossing.lean).
For a nonzero kernel vector $X>0$. If both endpoint squares are bounded
below by $\kappa I$ with $\kappa>0$, testing on $x$ and $(tx,y)$ gives

$$
\kappa X\le u^2Y,\qquad
\kappa(t^2X+Y)\le(1-t^2)^2e^2Y .
$$

In particular $t>0$. Combining each inequality with $LY\le u^2X$ yields

$$
\kappa L\le e^4\min\{t^4,(1-t^2)^2\}\le e^4/4.
$$

Thus $\kappa L>e^4/4$ prevents a crossing. The negative ground sign
propagates to each length covered by the hypotheses. If the bound
holds at every length, the [trial vector argument](../../Kitaev/Cut/Cubic.lean)
gives zero density at $1/(2+e)$.

## The finite range

The [previous certificate](../scale/README.md) at $a=0.126$ gives
$D_n(a)^2\succeq(h-d(N-7))I$ from $N=7$ onwards. We use the same
$h,d$ and change the coefficient in the nonnegative square
$\|D_n(a)v-15D_n(b)v\|^2$. Since the charge difference has square
$N(a-b)^2 I$, it suffices to check

$$
15/33000+(15/14)N(83/50000)^2\le h-d(N-7).
$$

The margin decreases with $N$ and is positive at 2242. It becomes
negative at 2243, which limits this calculation. The earlier short-chain
estimate covers $N\le6$. The fourth-order condition holds strictly at
$e=6383/50000$ and $\kappa=1/33000$.

## Reproduce the checks

After the [scale check](../scale/README.md#reproduce-the-checks), run
these commands from the B28 directory.

~~~sh
lake env python3 -B extensions/step/check.py --jobs 1 --resume
python3 -B extensions/step/verify.py
lake env bash -ec '
  export LEAN_PATH=.lake/step/out:.lake/scale/out:.lake/wide/out:.lake/long/out:.lake/finite/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/step/modules.txt
'
~~~
