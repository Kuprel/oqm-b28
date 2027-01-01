# Testing the minimum local slope in the left half

[Selection](LowMirrorMinimum.lean) · [Interval](LowMirrorSelect.lean) · [Angle](LowMirrorAngle.lean) · [Gap estimate](LowMirrorGap.lean) · [Linear test](LowMirrorLinear.lean) · [Quadratic test](LowMirrorQuadratic.lean) · [Transition](LowMirrorTest.lean) · [Replay log](records/replay.log)

At an interior root of the signed cut $D=D_n(t)$ let $u$ be a positive unit kernel vector and write $w_i=u^\top\gamma_i u$. If the density ever returns to positive values above the first zero, then at every sufficiently large $n$ Lean finds such a root and a site $i$ satisfying

$$
 49/500<t<798/4601,\quad 0<i\le n/2,\quad
 w_i=\min_{0\le j\le n}w_j,\quad 2w_0+(n-1)w_i\le0.
$$

Both endpoints have value $w_0>0$ by [reflection](../mirrorsite/README.md). The last inequality bounds how far below zero the minimum must fall if the sum is nonpositive.

## Two bounds on a directed change

Use the [directed field](../halfcharge/README.md) $L$ at $i$. At the selected site there must exist $r>0$ and $v>0$ with $(D+rL)v=0$ and $u^\top L v=0$. For any $c\ge0$ with $\|Dx\|\ge c\|x\|$ on the orthogonal complement of $u$, the same $r$ obeys

$$
 c w_0 < (n-1)r,\qquad tr < 1-t^2.
$$

Indeed, projecting $u$ off $v$ gives $(u^\top L u)^2\|v\|^2\le\|v\|^2-(u^\top v)^2$. Projecting $v$ off $u$ instead bounds $c^2$ times the right hand side by $r^2\|Lv\|^2$. Positivity of $v$ makes $\|Lv\|<\|v\|$. The other endpoint follows from the [strict residual estimate](../halfcharge/HalfChargeInterval.lean). Taking $c=0$ always works.

## Ways to exclude the selected site

The theorem `single` allows a different test for each root and minimizing site.

* **Slope.** Show $2w_0+(n-1)w_i>0$.
* **Linear inequalities.** Find $q$ and put $b=L^\top u+Dq$, $d=L^\top q$. Require $(n-1)b+cw_0d\ge0$ with at least one positive coordinate, and $tb+(1-t^2)d\ge0$. The two inequalities force $(b+rd)^\top v>0$ anywhere in the allowed interval. The two kernel equations give zero.
* **Quadratic form.** Write $A=(DL+LD)^{-1}D$ and $X=DA$. On $z\in\ker L$ with $u^\top z=0$ and $Az>0$, find a matrix $Q$ such that $Qz\ne0$ and
  $$
    \left((n-1)QXz+cw_0Qz\right)^\top
    \left(tQXz+(1-t^2)Qz\right)\ge0.
  $$
  The vector $z=Lv$ would make this negative because $Xz=-rz$. The theorem `single_simple` specializes to $c=0$ and allows either of the two matrices $I,A$ at each candidate vector.

The tests need coverage at arbitrarily large sizes. Establishing this coverage remains open.

## Reproduction

With the base library and the dependencies through `Interval98Bracket` built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/lowmirror/check.py
~~~

The checker rebuilds the remaining dependencies and seven modules, audits 27 statements and replays 68 declarations.
