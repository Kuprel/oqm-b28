# Halving a directed field test

[Dimension](HalfChargeSpace.lean) · [Elimination](HalfChargeLift.lean) · [Kernel correspondence](HalfChargeKernel.lean) · [Range](HalfChargeInterval.lean) · [Obstruction](HalfChargeWitness.lean) · [Quadratic forms](HalfChargeForm.lean) · [Transition tests](HalfChargeTest.lean) · [Replay](records/replay.log)

Let $D=D_n(t)$ be the symmetric cut charge on $n$ free bits, with $t>0$. At a site $0\le i<n$, let $L$ be the [directed field](../tiltfield/README.md) that flips an empty bit to an occupied bit, multiplied by the parity sign of the preceding bits. Define

$$
 M=DL+LD,\qquad E=\ker L,\qquad A=M^{-1}D,\qquad X=DA.
$$

The space $E$ consists of vectors supported on configurations with bit $i$ occupied. Lean proves $L^2=0$, $LL^\top+L^\top L=I$ and $\mathrm{im}\,L=E$. In particular $2\dim E=2^n$.

## An exact reduction

The matrix $M$ is invertible and commutes with $L$. For $z\in E$ one has $LAz=z$ and $Xz\in E$. For **every real** $r$,

$$
 \det(D+rL)=0 \quad\Longleftrightarrow\quad
 \exists z\in E\setminus\{0\},\quad Xz=-rz.
$$

The maps $v\mapsto Lv$ and $z\mapsto Az$ invert one another between the two kernels. The proof works in the original coordinates, so the reduction needs no choice of basis.

## What a second transition would require

At every sufficiently large cut there would be an interior root $t$, a positive unit vector $u$ with $Du=0$, an interior site $0<i<n$, and a vector $z\in E$ satisfying

$$
 u^\top z=0,\qquad Az>0,\qquad Xz=-rz,\qquad 0<tr<1-t^2 .
$$

The final upper bound comes from the [residual](HalfChargeBound.lean)

$$
 R_i(v)=t v^\top Mv+(1-t^2)\|Lv\|^2.
$$

At $i=0$, writing $v=(a,b)$, this equals $\|T a-t b\|^2$ with $T$ the next flip. For $i>0$ one sums the two residuals at $i-1$ on the two branches and adds $2t\|b\|^2$ when $i=1$. Thus it is strictly positive at a positive vector for every interior site. At a perturbed kernel vector $v=Az$ the same expression equals $(1-t^2-tr)\|z\|^2$.

## Tests at the original root

For a matrix $Q$ define the form

$$
 C_Q(z)=(1-t^2)(Qz)^\top(QXz)+t\|QXz\|^2.
$$

The required eigenvector makes this equal to $-r(1-t^2-tr)\|Qz\|^2$. Hence it makes **both** $C_I$ and $C_A$ negative. The theorem `single_two` gives the single-transition conclusion if, for arbitrarily large sizes, at least one of the two forms is nonnegative at each candidate $z\in E$ with $u^\top z=0$ and $Az>0$, for every such root and site. The theorem `single` also allows a different matrix $Q$ when $Qz\ne 0$ on those candidates. Establishing these inequalities at unbounded sizes remains open.

## Reproduction

With the base library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/halfcharge/check.py
~~~

The checker builds the dependencies and eight modules, audits 36 statements and replays 54 declarations.
