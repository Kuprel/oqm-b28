# A component test that tolerates negative entries

[Triangular operator](CutRaiseAction.lean) · [Two couplings](CutRaiseComparison.lean) · [Bulk estimate](CutRaiseEnergy.lean) · [Interval criterion](CutRaiseLimit.lean) · [Counterexample](CutRaiseExample.lean) · [Replay](records/replay.log)

A tempting way to prove that the cut root is unique would be to split the direction matrix $G$ into two triangular parts and prove that one of them takes positive kernel vectors to nonnegative vectors. **Lean proves that this test fails with 22 free bits.** It also proves that a weaker bound would suffice for the infinite chain.

## The split

Use the [two-pin cut](../../Kitaev/Cut/Cube.lean) with $n$ free bits, parameter $t=1/\alpha-2$ and signed charge $D_n(t)$. Define

$$
 A_0=[1], \qquad
 A_{n+1}=\begin{pmatrix} A_n&0\\ 2I&-A_n\end{pmatrix}.
$$

Then $A_n^2=I$ and $A_n+A_n^\top=2G_n$ where $G_n=\partial_t D_n(t)$. In terms of occupied positions $i_1<\ldots<i_m$ of $x$,

$$
 (A_nu)(x)=(-1)^m u(x)+2\sum_{j=1}^m(-1)^{j-1}u(x\setminus\{i_j\}).
$$

In particular $(A_nu)(\varnothing)=u(\varnothing)$. If $A_nu\ge0$ at every positive root, two positive kernel vectors at distinct roots would have strictly positive $G_n$ pairing. This contradicts [orthogonality for the direction](../localize/CutDirection.lean).

## The failing row

Take $n=22$ and $x=\{4,5,8,9,10,15\}$, counting from zero. Its index is 34608. At the [unique positive root](../cutplus/CutPlusN22.lean) Lean proves

$$
 10000(A_{22}u)(x)+569u(x)<0
$$

for the positive unit kernel vector $u$. At the same time $u^\top G_{22}u>0$. Thus the failing row is compatible with a positive derivative. The [integer check](CutRaiseBox.lean) uses the upper endpoint $w+z$ for a positive coefficient and the lower endpoint $w-z$ for a negative coefficient. The [block argument](CutRaiseGrid.lean) invokes the [pointwise enclosure](../cutbarrier/CutBarrierRoot.lean) on one common positive rescaling of $u$.

## What remains possible

Write $D_n(t)u=r u$ and $D_n(s)v=qv$ for positive unit ground vectors of the respective squares, with $0<t<s\le1$. If $A_nu\ge-d u$ and $A_nv\ge-d v$ entrywise, where $d\ge0$, then

$$
 r\le q+(s-t)d.
$$

Indeed $2u^\top G_nv=u^\top A_nv+v^\top A_nu\ge-2d\,u^\top v$, and $u^\top v>0$. When the bulk density at $s$ is zero, the signed value $q$ is negative. Using $r\ge t-1$ and a cut trial vector yields

$$
 (n+1)e(1/(2+t))\le r^2+1\le 2(d^2+1).
$$

Fix $s=1/p-2$, where $p$ is the first zero. For each fixed $0<t<s$ it would suffice to find unbounded sizes where both bounds hold and $(d^2+1)/(n+1)$ tends to zero. The loss $d$ can depend on $n$ and the pair. The theorem `single` uses precisely this condition in the form $m(d^2+1)\le n+1$ for arbitrarily large integers $m$. This hypothesis remains open.

## Reproduction

With the same requirements as [the 22-bit check](../cutplus/README.md), from the B28 directory,

```sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/cutraise/check.py
```

The [checker](check.py) regenerates the 22-bit proposal, rebuilds the required proof modules, audits 26 statements and replays 65 declarations across seven modules.
