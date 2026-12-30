# A one-pin criterion for zero bulk density

Fix $\varepsilon>0$ and put $\alpha=1/(2+\varepsilon)$. Write $b=e(\alpha)$ for the bulk energy density. The cut has $N=n+1$ sites and $n$ free bits. Start with its signed matrix $D_n$ and remove the right pin, giving $C_n=D_n+L_n$, where $L_n$ is parity on the $n$ bits. Define

$$
s_n^2=\min_{\|x\|=1}\|C_nx\|^2 .
$$

The [threshold theorem](SpliceCriterion.lean) and [growth estimate](SpliceRate.lean) give

$$
b=0\quad\Longleftrightarrow\quad
s_n^2<\tfrac12\ \text{for every }n\ge0,\qquad
\left|\sqrt{2Nb}-\alpha s_n\right|\le2 .
$$

Every **single** length with $s_n^2\ge 1/2$ therefore proves positive density, including equality. In the other direction it suffices to bound the squared norms of unit trial vectors by any fixed constant along an unbounded set of lengths.

## Reading the result from a positive vector

Let $u_n$ be the positive unit ground vector of $C_n^2$. The [vacuum row](SpliceArm.lean) gives $C_nu_n=s_nu_n$ with

$$
s_n=\varepsilon R_n,\qquad
R_n=1+\frac{\sum_{|x|=1}u_n(x)}{u_n(0)} .
$$

Both $s_n$ and $R_n$ strictly increase with length at fixed coupling. Indeed, writing $u_{n+1}=(x,y)$, the first block equation gives $(s_{n+1}-s_n)\langle u_n,x\rangle=\varepsilon\langle u_n,y\rangle$. Both inner products are positive.

The [scaling law](SpliceSignal.lean) is

$$
\lim_{n\to\infty}\frac{R_n}{\sqrt{n+1}}
=\frac{\sqrt{2e(\alpha)}}{1-2\alpha}.
$$

In particular, there is no intermediate regime with $R_n$ unbounded and $o(\sqrt n)$. At zero density it satisfies $\sqrt2\,\varepsilon R_n<1$ at every length.

## Why the strict threshold is one half

1. [Reflect](SpliceTwin.lean) the cut to move the missing pin to the opposite end. Its signed value is still $s_n$. Write $C'_n=D_n+T_n$ with $T_n$ the first bit flip. At $n=0$ use $T_0=L_0=1$.
2. Join the two arms on a middle bit. With $X,Z$ the Pauli matrices, set $B=C_n\otimes X\otimes I+I\otimes Z\otimes C'_n$ and $J=L_n\otimes I\otimes T_n$. The full signed cut is $D_{2n+1}=B-J$. Because $XZ+ZX=0$, the least squared value of $B$ is $2s_n^2$. A [positive ground vector](SpliceProduct.lean) has the two positive arm vectors at the ends and $(1+\sqrt2,1)$ in the middle. Its signed value is $\sqrt2\,s_n$. The [quadratic form argument](SpliceEigen.lean) works even when the square has disconnected support.
3. [Vary the junction](SpliceCross.lean) by setting $D(t)=D_{2n+1}+tJ$. Since $J^2=I$, the off-diagonal of $D(t)^2$ interpolates linearly between those at $0$ and $1$. It remains nonpositive and stays connected for $t<1$. At $t=1$ the explicit positive vector determines the sign. When $b=0$, the full cut starts with a negative signed value. The change to a positive value forces a unit kernel vector $w$ at some $0<t<1$.
4. At this crossing $Bw=(1-t)Jw$. Taking norms and using $J^\mathsf{T}J=I$ gives [the strict estimate](SpliceBound.lean) $2s_n^2\le (1-t)^2<1$.
5. Restoring the remaining endpoint to form $A_n=C_n+T_n$ changes the least singular value by at most one. The [two trial inequalities](SpliceRate.lean) and the [cut comparison](../../Kitaev/SpinEstimate.lean) give the stated error estimate. Boundedness on arbitrarily large cuts forces zero density.

## The single-transition question

Let $p$ be the least zero in $[0,1/2]$. The [comparison theorem](SpliceInterval.lean) proves the following equivalence.

* The density vanishes throughout $[p,1/2]$.
* For every $0<\varepsilon<t$ there is a finite $K\ge0$ independent of $n$ such that $R_n(\varepsilon)\le K R_n(t)$ for all $n$.

For sufficiency it already works to obtain the comparison at arbitrarily large lengths for each pair with $t\le (1-2p)/p$. For necessity, when the density at $t$ is positive, the scaling estimate controls the ratio. When the density there vanishes, interval membership bounds the numerator and $R_n(t)\ge1$.

The equivalence leaves one task open. The comparison across couplings still needs proof. Strict increase in length alone cannot establish it.

## Reproduction

Run from the B28 project root.

~~~sh
nice -n 19 lake build Kitaev.Cut.Transitions
nice -n 19 lake env python3 -B extensions/splice/check.py
~~~

The [checker](check.py) builds [CutPin](../neighborhood/CutPin.lean) and the ten modules here in a fresh directory. It replays their declarations and checks the axiom lists of all public theorems in this extension and the imported crossing theorem. See the [kernel record](records/replay.log) and [axiom audit](records/axioms.txt).
