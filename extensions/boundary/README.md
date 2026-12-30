# Detecting zero bulk energy at the first bond

Let $p$ be the first zero of the periodic energy density $e(\alpha)$ on $[0,1/2]$. This extension proves a local criterion for zero density and reduces the single-transition question to comparing one bond at two couplings. The comparison for unbounded lengths is open.

## The measurement

Write $t=1/\alpha-2>0$. Take the [one-pin charge](../splice/SpliceArm.lean) $C_n(t)$ on $n$ free bits. Add a site at the left with its own coefficient $r$. The [new charge](BoundaryInsert.lean) is

$$
P_n(t,r)=
\begin{pmatrix}
 C_n(t)&rI\\
 rI&-C_n(t)-2T_n
\end{pmatrix}.
$$

Here $T_n$ flips the first free bit, with $T_0=I$. Let $v$ be the normalized nonnegative ground vector of $P_n(t,r)^2$ chosen in the proof. Measure

$$
B_n(t,r)=\left\langle v,
\begin{pmatrix}0&T_n\\ T_n&0\end{pmatrix}v\right\rangle,
\qquad D_n(t,r)=r-B_n(t,r).
$$

The matrix flips just the first two free bits when $n\ge1$. Computing the state still involves the full finite chain. The [first-bond identities](BoundaryPair.lean) give $0\le B_n(t,r)\le r$ for $r\ge0$.

**[Theorem zero_iff_bond](BoundaryZero.lean)** gives

$$
e(1/(2+t))=0\quad\Longleftrightarrow\quad
\lim_{n\to\infty}B_n(t,r)=r\ \text{ for every }0<r\le t.
$$

At a zero, the convergence is uniform for $0\le r\le t$. For any choices $r_i\in[0,t]$ and any $m$,

$$
\sum_{i=0}^{m-1}D_i(t,r_i)^2 < \tfrac12-t^2 .
$$

When the density is positive, there exist a fixed integer $m>0$ and a fixed $x>0$ such that every $m$ consecutive lengths include some $n$ with $D_n(t,jt/m)>x$ for some $1\le j\le m$.

## The remaining comparison

Fix any constants $K\ge0$ and $d>0$. By [single_iff_comparison](BoundaryLocal.lean), a single transition is **equivalent** to this statement.

For each fixed rational triple $0<r\le a<b$ with $b-a<d$, and each $\eta>0$, every sufficiently large $n$ satisfies

$$
D_n(a,r)\le K D_n(b,r)+\eta
$$

whenever the smallest and largest positive roots of the two-pin determinant at length $n$ strictly enclose $a$ and $b$. The starting length may depend on the triple and the tolerance. In particular, the simple order $B_n(b,r)\le B_n(a,r)$ under these conditions would suffice by taking $K=1$.

The parameter $r$ stays fixed while the rest of the chain changes. A hypothetical return to positive density would violate the comparison for some fixed rational triple, however small the prescribed upper bound $d$ on the separation of the two bulk parameters.

## Finite error and the proof

Set $L(t)=2(2+t)^2 e(1/(2+t))$, $F_n(t)=\min\operatorname{spec}(C_n(t)^2)$ and $H(t)=2+2\sqrt2(2+t)$. The [boundary anticommutator](BoundaryError.lean) bounds the error in the change of **squared** charge independently of the starting length,

$$
\left|F_{n+m}(t)-F_n(t)-mL(t)\right|\le H(t).
$$

Let $W_n(t,r)$ be the lowest eigenvalue of $P_n(t,r)^2$. It is nondecreasing in $r\ge0$ by pairing the signed eigenvalue equations at two coefficients with nonnegative ground vectors. It runs from $F_n(t)$ at $r=0$ to $F_{n+1}(t)$ at $r=t$. Holding the ground vector at $r$ fixed gives

$$
W_n(t,s)\le W_n(t,r)+2(s-r)D_n(t,r)+(s-r)^2.
$$

Taking $s=B_n(t,r)$ gives $D_n(t,r)^2\le F_{n+1}(t)-F_n(t)$ for $0\le r\le t$. At a zero, $F_n(t)<1/2$ by [the splice bound](../splice/SpliceBound.lean), so summing proves the uniform saturation claim.

Conversely, take $m\ge1$ and use the finite grid

$$
G_{m,n}(t,a)=\frac{2a}{m}\sum_{i=0}^{m-1}\sum_{j=1}^{m}
D_{n+i}(t,ja/m).
$$

Applying the same trial inequality in both directions at neighboring grid points and summing gives the [explicit estimate](BoundaryGrid.lean)

$$
\left|G_{m,n}(t,t)/m-L(t)\right|\le \frac{H(t)+t^2}{m}.
$$

It holds for every $n\ge0$. For $0\le a\le t$ the corresponding upper bound is $G_{m,n}(t,a)\le m L(t)+H(t)+a^2$. A positive $L(t)$ therefore forces a persistent deficit. If a single transition fails, [continuity gives arbitrarily close rationals](BoundaryRational.lean) $0<a<b$ inside the limiting root interval with $L(a)>K L(b)$. The two estimates force [a difference growing at least linearly in $m$](BoundaryTest.lean) between $G_{m,n}(a,a)$ and $K G_{m,n}(b,a)$ for every sufficiently large $m$ and every $n\ge m$. A pointwise comparison at the finitely many rational grid points would contradict this estimate.

## Reproduction

From the project root run

~~~sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/boundary/check.py
~~~

The [checker](check.py) rebuilds and replays 26 modules with 301 declaration types, then checks the axiom lists of the 55 new theorems. See the [kernel replay](records/replay.log) and [axiom audit](records/axioms.txt).
