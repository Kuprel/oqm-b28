# One first-bond measurement detects zero density

Consider the [one-pin chain](../splice/README.md) at $t=1/\alpha-2>0$. With $n$ free bits in its tail, insert a bit of coefficient $r$ at the left. Let $B_n(t,r)$ be the [expectation of the flip of the first two bits](../boundary/README.md) and let $D_n(t,r)=r-B_n(t,r)$.

**[Theorem zero_iff_uniform_chain](PropagationGap.lean)** gives

$$
e(1/(2+t))=0
\quad\Longleftrightarrow\quad
\lim_{n\to\infty}B_n(t,t)=t.
$$

This requires only the ordinary chain at each length. The same equivalence holds with any single fixed $0<r\le t$ and limit $r$. The [previous criterion](../boundary/BoundaryZero.lean) used the family of all such coefficients.

At positive density there is a [uniform gap](PropagationGap.lean). There exist $x>0$ and $N$ such that

$$
n\ge N,\qquad 0<r\le t
\quad\Longrightarrow\quad
\frac{D_n(t,r)}r>x.
$$

The coefficient may tend to zero with the length. Here the gap refers to the shortfall in the expectation. The proof uses no lower bound on the energy difference between the ground and excited states.

## A sufficient comparison allowing exceptions

Let $p$ denote the first zero on $[0,1/2]$. Fix any $d>0$. The [single-transition theorem](PropagationSparse.lean) says that zero density throughout $[p,1/2]$ is **equivalent** to the following comparison of ordinary chains.

* Fix a rational $a>0$ and a tolerance $x>0$.
* Choose a threshold $y>0$ and a fraction $c>0$. Both may depend on $a,x$ and must work for every rational $a<b<a+d$.
* For each such $b$, find blocks of lengths $n,n+1,\ldots,n+m-1$ with both $n$ and $m$ arbitrarily large. Whenever the smallest and largest positive roots of the two-pin determinant at $n$ strictly enclose $a$ and $b$, at least $cm$ indices $j$ in the block must satisfy
  $$
  D_j(a,a)\le x \quad\text{or}\quad D_j(b,b)\ge y.
  $$

The comparison remains open. A positive fraction of successes suffices, even if the other indices fail. The [more general result](PropagationSparse.lean) allows arbitrary choices $R(a)\in(0,a]$ on the left and $S(a,b,j)\in[0,b]$ on the right. In particular, one can use the same coefficient $\min(r,a)$ on both sides for any fixed $r>0$.

If a single transition fails, there is a [fixed rational $a$](PropagationNear.lean) of positive density with nearby rational choices of $b$ of arbitrarily small scaled density $L(b)=2(2+b)^2e(1/(2+b))$. The gap at $a$ rules out the first way of succeeding when $x$ is small. By [counting the remaining successes](PropagationCount.lean), their number in a block is at most

$$
\frac{mL(b)+2+2\sqrt2(2+b)}{y^2}.
$$

Choosing $b$ after $y,c$ contradicts the required fraction. Conversely, if the zero set is an interval, the earlier [saturation bound](../boundary/BoundaryZero.lean) ensures success at every sufficiently late length in the limiting root interval. Outside it the root condition eventually fails.

## Why one measurement suffices

Index all $n+1$ free bits from zero. Let $C$ be the signed charge with first coefficient $r$ and remaining coefficients $t$. Use the nonnegative normalized ground state $u$ of $C^2$ satisfying $Cu=su$, $s>0$. For the single flips $X_i$, set

$$
r_0=r,\qquad r_i=t\ (i>0),\qquad
x_i=\frac{s\langle u,X_i u\rangle}{r_i}.
$$

The [boundary identity](../boundary/BoundaryPair.lean) gives $x_0=D_n(t,r)/r$. A [quadratic inequality](PropagationThreshold.lean) propagates smallness into the chain,

$$
t^2 x_{i+1}^2\le 2 A_{i+2} x_i,\qquad
A_k=56(1+t) k(t+2)(k+2),\qquad i+3<n+1.
$$

1. [Remove the first $k=i+2$ interactions](PropagationStrip.lean) from $C^2-s^2I$ by adding an entrywise nonnegative matrix $S$. After a scalar shift included in $S$, the resulting matrix $M$ acts only on the tail, is symmetric and has nonpositive off-diagonal entries. It commutes with the first $k$ flips and satisfies $Mu=Su\ge 2r_i X_iX_{i+1}u$ entrywise.
2. Put $f=X_i u$ and $v=X_{i+1}u$. Then $Mf\ge 2r_i v$ and $Mu,Mv\ge0$. The [contact inequality](PropagationContact.lean) tests $M$ on the positive part of $h v-f$. For any $h\ge0$ it gives
   $$
   2r_i h\langle u,v\rangle\le
   2r_i\langle u,f\rangle+h^2\langle u,Mv\rangle .
   $$
   At a zero of the positive part, the image is nonpositive. At a positive coordinate, it is at most the image of $h v-f$ there. Summing against $u$ proves the estimate.
3. The [error bound](PropagationCost.lean) gives $s\langle u,Mv\rangle\le A_k$. The factor $s$ matters because it can grow with length. The matrix $S$ is bounded entrywise by a sum of multiples of the identity and adjacent flips. After the additional $X_{i+1}$ this leaves products $V$ of one or three flips. In $2s\langle u,Vu\rangle=\langle u,(CV+VC)u\rangle$, the [anticommutator](PropagationCharge.lean) cancels the long tail exactly. Rescaling $h$ by $r_i$ and optimizing gives the quadratic inequality.
4. Write $F_m(t)$ for the one-pin least squared charge on $m$ free bits. If $x_i\le y$ for $0\le i\le m$ and $m+2\le n$, the [block estimate](PropagationBlock.lean) gives
   $$
   F_m(t)\le (1+t-r)^2+2t(t+2)(m+1)y.
   $$
   The proof [splits off the block](PropagationJoin.lean) with a change of basis on one bit. Its charge $Y$ anticommutes with the back charge and the connecting term has norm at most $1+t-r$. Pairing $Cu=su$ with $Yu$ yields $F_m(t)\le 2s\langle u,Yu\rangle+(1+t-r)^2$. Only [single flips in the block](PropagationFront.lean) contribute to the expectation.

At positive density choose $m$ with $F_m(t)>(1+t)^2$ and then $y>0$ small enough to contradict the block estimate. Starting with $z_m=y$, set $z_i=\min(z_{i+1}, t^2 z_{i+1}^2/(2 A_{i+2}))$ down to $i=0$. The [explicit gap](PropagationGap.lean) is $x_0>z_0$ for every $n\ge m+2$ and $0<r\le t$. These constants can be very small. The bound serves to distinguish positive density from zero.

## Reproduction

From the project root run

~~~sh
nice -n 10 lake build Kitaev.Cut.Transitions
nice -n 10 lake env python3 -B extensions/propagate/check.py
~~~

The [checker](check.py) builds and replays 44 modules with 559 declaration types, then checks the axiom lists of 114 new theorems. See the [replay log](records/replay.log) and the [axiom audit](records/axioms.txt).
