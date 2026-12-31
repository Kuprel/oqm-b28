# Four positive overlaps at neighboring roots

[Walsh transform](WalshTransform.lean) · [Uniform comparison](WalshCompare.lean) · [Balance identity](WalshBalance.lean) · [Summability](WalshBudget.lean) · [Single transition tests](WalshTest.lean) · [Replay](records/replay.log)

When a positive root $t$ of the cut determinant at size $n$ is followed by a larger root $r$ at size $n+1$, the two positive unit kernel vectors impose a constraint on the four entries of one matrix. The bound scales with the overlap of the vectors themselves. This is useful even when that overlap is small.

Lean proves the constraint and a necessary condition for a second transition in the periodic chain. Excluding the necessary condition for unbounded sizes remains open.

## The matrix

Use $t=1/\alpha-2$, with $n$ free bits and $N=n+1$ sites at the shorter length. Let $D_n(t)u=0$ and $D_{n+1}(r)v=0$ with $0<t<r\le1$. Write $v=(x,y)$ according to the first bit. Let $T$ flip the first bit of the shorter configuration and $J$ the first two bits, flipping only the available bits for very short chains. Set

$$
\begin{pmatrix} A&C\\ B&U\end{pmatrix}
=\begin{pmatrix}
\langle u,x\rangle & \langle u,Tx\rangle\\
\langle u,y\rangle & \langle u,Ty\rangle
\end{pmatrix},
\qquad F=\langle u,Jy\rangle,\qquad H=B+C+F.
$$

All these overlaps are positive. The [main estimate](WalshBalance.lean) gives

$$
r^2\left(H+|2U-rA|\right) \le 14(r-t) N A.
$$

For instance, if $r$ is bounded below by a fixed positive number and $N(r-t)$ tends to zero, the matrix divided by $A$ approaches a diagonal matrix with diagonal entries $1,r/2$. In particular $B/A,C/A,F/A$ all tend to zero.

## Why the same scale works at every site

The [transform](WalshTransform.lean) uses the real Walsh characters on the bit cube ordered by reversed prefix parities. It multiplies inner products by $2^n$. It commutes with the charge. Ground vectors are [strictly positive in both bases](WalshGround.lean), by simplicity and the value at the empty configuration.

Writing hats for transforms on the shorter chain, $\widehat x>0$ and $|\widehat y|\le\widehat x$ pointwise. This follows by evaluating the transform of $v$ at the two values of its last bit. [Any sequence of flips](WalshShift.lean) changes only signs after transformation. Thus for every product $P$ of flips,

$$
\langle u,Px\rangle\le A,\qquad \langle u,Py\rangle\le A.
$$

One can also put arbitrary signs on entries of either translated vector and bound the absolute value of the overlap by $A$, since the original entries are nonnegative. This controls the individual [signed terms](../farsign/FarSignSpin.lean) of the cut direction $\Gamma_n$ even at the far end of the chain. In the two [adjacent root identities](../turn/TurnPair.lean) it yields

$$
|\langle\Gamma_n u,x\rangle|,\ |\langle\Gamma_n u,Ty\rangle|\le N A,
\qquad r^2 H\le 6(r-t)N A.
$$

The [remaining entry](WalshBalance.lean) follows by squaring the upper component equation and using symmetry.

$$
r(2U-rA)=\langle u,(D_n(r)^2-D_n(t)^2)x\rangle.
$$

In the [row formula](../logratio/LogRatioSquare.lean) the diagonal changes by at most $6(r-t)N$. Each outgoing move contributes a change of $2(r-t)$ times a translated vector. The same comparison with $A$ bounds the absolute value of the right side by $8(r-t)N A$.

## Consequence for the limiting density

Let $p$ be the first zero of $e$. If $e$ were positive again above $p$, the [interior root theorem](../turn/README.md) would supply an increasing sequence $t_n$ at all sufficiently large sizes. Its roots are bounded away from zero. For each pair put $t=t_n$, $r=t_{n+1}$. Then

$$
\sum_n\frac{H+|2U-rA|}{(n+1)A}<\infty
$$

by comparison with the sum of the increments $t_{n+1}-t_n$. For every $\varepsilon>0$, [both inequalities](WalshRare.lean)

$$
H<\varepsilon A,\qquad |2U-rA|<\varepsilon A
$$

must hold together outside a set of sizes with finite sum of $1/(n+1)$. The theorem retains the two nonpositive direction expectations of the root sequence.

Three sufficient tests follow.

* A fixed $K\ge0$ with $U\le KH$ at all sufficiently large sizes for every increasing pair of positive roots [would suffice](WalshTest.lean). Since $U\le A$, one can use $A\le KH$ as well.
* It suffices to exclude simultaneous occurrence of the two strict inequalities at sizes with divergent sum of $1/(n+1)$, for a single $\varepsilon>0$.
* More generally, [single_of_comparison](WalshBudget.lean) allows any nonnegative sequence $f_n$ with divergent sum of $f_n/(n+1)$. It is enough to prove $H+|2U-rA|\ge f_n A$ for the pairs in [Comparison](WalshBudget.lean).

## Verification

The [audit](WalshAudit.lean) checks all 102 theorems. The [kernel replay](records/replay.log) checks 562 declarations across 48 modules. From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/walsh/check.py
~~~
