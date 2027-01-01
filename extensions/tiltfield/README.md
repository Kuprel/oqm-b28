# A directed change at one site

[Transition theorem](TiltFieldTest.lean) · [Second zero](TiltFieldZero.lean) · [Inverse](TiltFieldInverse.lean) · [Check](check.py) · [Kernel replay](records/replay.log)

A second bulk transition would force a **strictly negative real eigenvalue with a strictly positive right eigenvector** for a matrix built at the original cut root. This reduces the interval question to an exclusion test on an unbounded sequence of finite cuts. The general exclusion is open.

## The matrix to test

Fix a positive determinant root $t$ strictly between the first and last positive roots of the [signed cut charge](../../Kitaev/Cut/Cube.lean) $D=D_n(t)$. For each $0<i<n$ keep just the part $L$ of [the field](../onefield/OneFieldSpin.lean) $\gamma_i$ mapping bit $i$ from empty to occupied. Compute

$$
 H=D^2,\qquad M=DL+LD,\qquad C=M^{-1}H.
$$

[Lean proves](TiltFieldTest.lean) that it suffices to exclude $Cv=-r v$ with $r>0$ and $v>0$, at every such root and site, for arbitrarily large $n$. The required eigenvector would also satisfy $(D+rL)v=0$ and $u^{\mathsf T}L v=0$ for a positive kernel vector $u$ of $D$.

## Why the test works

The [one-field reduction](../onefield/README.md) gives an interior site with $u^{\mathsf T}\gamma_i u<0$ in every large cut if the bulk density returns to positive values. The [directed change](TiltFieldDirection.lean) satisfies

$$
 L+L^{\mathsf T}=\gamma_i,\qquad L^2=0,\qquad (D+rL)^2=H+rM.
$$

[Block recursion](TiltFieldBlock.lean) gives [nonpositive off-diagonal entries](TiltFieldWeight.lean) for $M$ and a vector $w>0$ with $Mw>0$. A [minimum ratio argument](TiltFieldInverse.lean) gives invertibility and entrywise nonnegativity of the inverse.

For $r\ge 0$, the off-diagonal entries of $H+rM$ stay nonpositive, with a connected graph. The [positive unit vector](TiltFieldPositive.lean) from the [nonsymmetric comparison theorem](../split/PositiveDirection.lean) $v_r$ on its Perron ray satisfies $(D+rL)v_r=s_r v_r$ and

$$
 s_r u^{\mathsf T}v_r=r u^{\mathsf T}L v_r .
$$

At $r=0$ the mixed expectation on the right, before multiplying by $r$, equals $u^{\mathsf T}\gamma_i u/2<0$. For [large enough](TiltFieldFar.lean) $r$, the inequality $(H+rM)w>w$ gives $s_r^2>1$ and the unchanged vacuum row gives $s_r\ge t-1$. Thus $s_r>0$. The [intermediate value argument](TiltFieldMiddle.lean) on the [compact set](TiltFieldCompact.lean) of normalized eigenvectors gives a mixed zero at some positive $r$. Then $s_r=0$, and multiplying the squared equation by $M^{-1}$ gives the claimed eigenpair.

## Reproduction

With the base library built, run at the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/tiltfield/check.py
~~~

The checker rebuilds the dependencies, [audits](TiltFieldAudit.lean) all 37 theorems and replays all 80 declarations in the ten new modules.
