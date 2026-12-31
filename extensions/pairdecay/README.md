# A bound on each individual mark count

[Coefficient theorem](PairDecayIndividual.lean) · [Complex estimate](PairDecayArc.lean) · [Wedge contraction](PairDecayWedge.lean) · [Replay](records/replay.log)

Fix a cut with $n>0$ free bits and a positive mark weight $t$. For [pairs of walks](../accum/README.md) of length $k$ each, count pairs with exactly $i$ total marks. Let $Z_i$ count all such pairs. Count the same pairs with one forward mark distinguished on either the singleton walk ($A_i$) or the empty walk ($B_i$). Write $\lambda=\lambda_n(t)$ for the leading eigenvalue of the walk matrix $W(t)$.

[PairDecay.individual](PairDecayIndividual.lean) gives a finite $M>0$, depending only on $n,t$, such that for **all** lengths $k\ge1$ and mark counts $i$,

$$
 |B_i-A_i|\, t^i\le\frac{M}{\sqrt{k}}\lambda^{2k},
 \qquad Z_i\,t^i\le\frac{M}{\sqrt{k}}\lambda^{2k}.
$$

The first estimate needs cancellation. Bounding the two counts separately via $kZ_i$ would lose a factor of $k$. The theorem controls concentrations of the signed difference. Its sign is still open in general.

## A complex tilt

Fix $-\pi\le\theta\le\pi$. Set $z=t e^{i\theta}$ and

$$
 P=W(t)/\lambda,\qquad U=W(z)/\lambda,\qquad V=2 z C/\lambda
$$

where $C$ counts forward moves. Both $U,V$ are entrywise dominated in absolute value by $P$. Write $u>0$ for the unit vector satisfying $Pu=u$. Start with $v_0=\mathbf 1$, $w_0=0$ and update

$$
 v_{k+1}=U v_k,\qquad w_{k+1}=U w_k+V v_k.
$$

These [recurrences](PairDecayWalk.lean) evaluate the ordinary and distinguished walks, each divided by $\lambda^k$. The [readout](PairDecayRead.lean) for the difference divided by $\lambda^{2k}$ is a sum of signed two by two minors over the singletons.

## Two contractions

1. The empty state admits both marked and unmarked loops. The [deficit in the triangle inequality](PairDecayCircle.lean) gives $|U_{00}|\le P_{00}-\delta\theta^2$ for some $\delta>0$. Choose a block length $L$ for which the first columns of $P^{L-1}$ and $P^L$ are strictly positive. [After a block](PairDecayLoss.lean) the deficit reaches every row in the norm weighted by $u$.
2. In propagating the minors of $v_k,w_k$ by two copies of $U^L$, the term with both inputs empty vanishes exactly. Its weight in the corresponding positive bound is strictly positive in every pair of rows. This yields a [strict contraction](PairDecayWedge.lean) even at angle zero. New distinguished steps within the block contribute a [remainder](PairDecayRemainder.lean) controlled by the ordinary walk bound.

Combining them with a common [rate](PairDecayUniform.lean) $r=1-c\theta^2\ge1/2$ gives constants $R,D$ independent of $k,\theta$ such that

$$
 |v_k(i)|\le R r^k u_i,\qquad
 |v_k(i)w_k(j)-w_k(i)v_k(j)|\le D r^k u_i u_j .
$$

Thus the two polynomials $B-A$ and $Z$ at $z$ are [bounded](PairDecayArc.lean) by a constant times $\lambda^{2k}r^k$. [Fourier inversion](PairDecayFourier.lean) isolates the coefficient at $i$. Finally the [integral estimate](PairDecayKernel.lean) follows from

$$
 (1-c\theta^2)^k\le (1+ck\theta^2)^{-1},\qquad
 \int_{-\pi}^{\pi}\frac{d\theta}{1+ck\theta^2}\le \frac{\pi}{\sqrt{ck}}.
$$

## Verification

The [audit](PairDecayAudit.lean) lists 68 theorems. The [kernel replay](records/replay.log) checks 1199 declarations across 133 modules against the base library. After following the [base build instructions](../../README.md#verify-the-proofs), run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/pairdecay/check.py
~~~

The checker accepts `--lake` for an alternate directory containing the prerequisite outputs.
