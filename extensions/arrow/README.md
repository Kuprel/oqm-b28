# One inserted forward move

[Main theorem](ArrowReturn.lean) · [First position](ArrowEndpoint.lean) · [Exact experiment](experiment.py) · [Lean replay](records/replay.log)

Consider paths on a cut with $n$ free bits. A new step is inserted at a prescribed position. The comparison asks whether this raises the fraction of paths starting at a singleton among those starting at a singleton or the empty configuration. The opposite end is free.

[Arrow.necessary](ArrowReturn.lean) proves that a return to positive energy density after the first zero would have the following consequence at **every sufficiently large cut**. There is a positive root $t$ strictly between the two extreme positive cut roots, with $t\le1$, and a position $k>0$ such that **every sufficiently long even suffix** gives a strictly smaller fraction after the insertion. The position is fixed before choosing the suffix length.

The single-transition statement would follow from the reverse weak inequality for arbitrarily large cuts, at every such root, at each positive position and for arbitrarily long even suffixes per position. This last comparison remains open.

## Counts

Use the [walk matrix](../pinrow/PinRowWalk.lean) $W=I+A+tB$ with the ordinary steps $A$ and marked steps $B$. Let $C$ count the following $n$ deterministic choices. Select bit $i$. If this bit is set, flip it and the next bit, omitting the second flip at the end. Otherwise do nothing. Lean proves $B=2(C+C^\top)$ in [ArrowCopy](ArrowCopy.lean).

For a prefix of length $k$ and a suffix of length $m$, form

$$
 x=W^{k+m}\mathbf1,\qquad y=W^k C W^m\mathbf1 .
$$

Write $H(x)=x_\varnothing$ and $S(x)=\sum_i x_{\{i\}}$. The comparison [Pass](ArrowCompare.lean) is

$$
 G=S(y)H(x)-S(x)H(y)\ge0 .
$$

The fraction is $S/(H+S)$. Both denominators are positive since the empty configuration has loops in $W$ and $C$ when $n>0$. The first position always passes. Indeed

$$
 H(Cx)=nH(x),\qquad S(Cx)=nS(x)+H(x)-(T x)_\varnothing,
$$

where $T$ flips the first bit. The [Fourier cone](../shade/README.md) gives $H(x)\ge (Tx)_\varnothing$ for every $m$ and $t\ge0$. The identity $C\mathbf1=n\mathbf1$ also gives equality at $m=0$.

## From a root to an insertion

Let $D=D_n(t)$ be the signed [cut charge](../turn/README.md) and $\Gamma$ its direction in $t$. Define the generally nonsymmetric matrix $F$ by

$$
 F_0=I,\qquad
 F_{n+1}=\begin{pmatrix}F_n&0\\2I&-F_n\end{pmatrix}.
$$

At a configuration with occupied bits $i_1<\cdots<i_d$, it acts by

$$
 (Fx)_a=(-1)^d x_a+2\sum_{\ell=1}^d (-1)^{\ell-1}x_{a\setminus\{i_\ell\}}.
$$

The [block identities](ArrowShift.lean) give $F^2=I$ and $F+F^\top=2\Gamma$. The [anticommutator](ArrowPencil.lean) is

$$
 DF+FD=\left[4n-2+2(n+1)t\right]I-4C.
$$

In particular a perturbation of the charge by $zF$ changes its square by a scalar and a multiple of just the forward move.

Take a positive unit vector $u$ at a positive root with $Du=0$. Put $\lambda=1+n(2+t)^2+(t-1)^2$. We have $D^2=\lambda I-W$ and $Wu=\lambda u$. Applying the anticommutator and multiplying by $D$ gives $(W-\lambda I)Fu=4DCu$. Consequently the sequence

$$
 f_k=\lambda^{-k}H(W^k F u)
$$

starts at $H(u)>0$ and obeys the [exact difference identity](ArrowFlux.lean)

$$
 f_{k+1}-f_k=4\lambda^{-k-1}H(DW^kCu).
$$

Along the even indices the [limit](ArrowLimit.lean) is $H(u)\langle u,\Gamma u\rangle$. A return supplies [roots with nonpositive expectation](../turn/TurnTest.lean). At such a root there must be a strict decrease at some finite position. The vacuum row gives

$$
 H(Dw)H(u)=t\big[S(w)H(u)-S(u)H(w)\big].
$$

Taking $w=W^kCu$ turns this decrease into a strict loss in the comparison with suffix vector $u$. By the [positive ground-state limit](../hinge/HingeLimit.lean), $\lambda^{-2j}W^{2j}\mathbf1$ converges to a positive multiple of $u$. The strict loss therefore persists for all sufficiently large $j$ with $m=2j$. This proof uses no derivative of a limit and needs no estimate of the spectral gap.

## Integer checks

[The independent experiment](experiment.py) uses each of the sizes and maximum total lengths $L$ in the [run log](records/counts.log). It checks every $k,m\ge0$ with $k+m\le L$ and every coefficient of $G$ through degree $2(k+m)$. It packs the nonnegative coefficients of a path vector into digits of a large integer using the row bound $n^2(1+10n)^L$ on the individual counts and their singleton sums. The two products are then convolved separately with integer arithmetic.

Across 10,156 pairs of lengths at 2 through 18 bits, 501,110 comparisons were strict and 29,382 were equal. Equality occurred exactly at degree zero or with no suffix. These are finite checks outside the Lean proof.

There is a small-size exception to an unrestricted coefficient conjecture. With one bit, $k=m=1$, the degree-four coefficient is $336-432=-96$. This does not affect the theorem, which needs arbitrarily large cuts and permits any unbounded sequence of even suffix lengths.

## Verification

The [audit](ArrowAudit.lean) covers 54 theorems. The [kernel replay](records/replay.log) covers 563 declarations across 52 modules against the base library. Follow the [base build instructions](../../README.md#verify-the-proofs) with the pinned toolchain. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/arrow/check.py
nice -n 10 python3 -B extensions/arrow/experiment.py \
  2:44 3:44 4:44 5:44 6:44 7:44 8:40 9:36 10:32 11:28 12:24 \
  13:22 14:20 15:18 16:16 17:14 18:12
~~~

The checker accepts `--lake` for a separate directory with the same prerequisite outputs. Only the timing column of the experiment depends on the machine.
