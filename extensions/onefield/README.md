# Varying one local field

[Transition theorem](OneFieldTest.lean) · [Second root](OneFieldAgain.lean) · [Strict bound](OneFieldStrict.lean) · [Check](check.py) · [Kernel replay](records/replay.log)

A second transition would force two zeros along a line where only **one interior field** changes. This must happen at every sufficiently large cut. Lean proves the implication. Ruling out these pairs at arbitrarily large sizes would settle the interval question.

## The finite test

Use the [signed charge](../../Kitaev/Cut/Cube.lean) $D_n(t)$ on $n$ free bits, with $t=1/\alpha-2$. Write $\gamma_0=X_0$, $\gamma_i=Z_0\cdots Z_{i-1}X_i$ and $X_n=I$. For each positive root $t$ strictly between the smallest and largest positive determinant roots, check that

$$
  \det(D_n(t)+r\gamma_i)\ne 0
  \qquad(0<i<n,\quad 0<r<1-t).
$$

By [one-field reduction](OneFieldTest.lean), it suffices to pass this test along any unbounded sequence of sizes. Equivalently, a failing site gives a positive real eigenvalue $r$ of $-\gamma_i D_n(t)$ in that interval. The original matrix at $r=0$ is already singular.

In fact a return of positive bulk density forces a pair with **strictly positive unit kernel vectors** $u,v$ at $0,r$ that obey

$$
 u^{\mathsf T}\gamma_i u < 0,
 \qquad u^{\mathsf T}\gamma_i v=0.
$$

## Why changing one field suffices

The [interior-root theorem](../turn/TurnSign.lean) would give a root with $u^{\mathsf T}\Gamma_n u\le 0$. The [direction](OneFieldSpin.lean) is $\Gamma_n=\sum_{i=0}^n\gamma_i$. The first term has positive expectation. The last has nonnegative expectation by [duality](../../Kitaev/Cut/Dual.lean). Thus [an interior term](OneFieldInside.lean) has negative expectation.

Fix that $i$. For $r\ge 0$, put $A_r=D_n(t)+r\gamma_i$. Its [square](OneFieldStep.lean) has nonpositive off-diagonal entries and a connected graph. Let $v_r$ be the positive unit ground vector of the square, and let $s_r$ satisfy $A_r v_r=s_r v_r$. At zero, $v_0=u$. Symmetry gives

$$
 r u^{\mathsf T}\gamma_i v_r = s_r u^{\mathsf T}v_r.
$$

The [vacuum row](OneFieldEnd.lean) gives $s_r\ge t-1$. The [anticommutator estimate](OneFieldPair.lean) gives $s_r v_r^{\mathsf T}\gamma_i v_r\ge t-1+r$. As $\gamma_i$ is a symmetric involution, $s_2>0$. Thus the mixed expectation starts negative and ends positive. A [compactness argument](OneFieldCross.lean) gives a zero of the mixed expectation for some $0<r<2$, and the displayed identity then forces $s_r=0$. The anticommutator estimate is [strict](OneFieldStrict.lean) on a positive vector at an interior site, giving $r<1-t$.

## Reproduction

With the base library built, run at the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/onefield/check.py
~~~

The checker rebuilds the dependencies, [audits](OneFieldAudit.lean) all 38 theorems and replays all 62 declarations in the nine new modules.
