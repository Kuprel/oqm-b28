# Counting a distinguished forward mark

[Single-transition criterion](AccumReturn.lean) · [Integer counts](AccumPairs.lean) · [Independent test](experiment.py) · [Kernel replay](records/replay.log)

Take two walks of the **same length** $k$ on the cut with $n$ free bits. One starts with exactly one bit set and the other starts empty. Both end freely. Condition on a combined total of $i$ marks. Which walk contains more forward marks on average?

[Accum.single](AccumReturn.lean) proves that the single transition follows if the answer favors the singleton or is a tie, for arbitrarily large $n$, arbitrarily large $k$ at each such $n$, and every $i$ from $0$ to $2k$. There is also slack in this test. A return to positive density would force a deficit exceeding any prescribed fraction below one half of a reference count at **every** sufficiently large cut and then **every** sufficiently large length. The remaining question is whether these deficits can be excluded.

## The integer inequality

An ordinary step is either a stay or one of four copies of a site choice. At a chosen site with a set bit, flip the following two bits. Otherwise stay. Always omit flips beyond the last bit. For a marked step take two copies each of the following choices.

* A forward move selects a site and, if its bit is set, flips that bit and the following one. Otherwise stay.
* A reverse move traverses one of the forward edges in reverse. Keep loops and multiplicities, including their orientation labels.

Let $C$ be the forward matrix, with rows indexed by starting states, and $W$ the [walk matrix](../arrow/README.md) with weight $t$ per mark. Thus $W=W(0)+2t(C+C^\top)$. Define

$$
 V_0=\mathbf1,\quad Y_0=0,\qquad
 V_{k+1}=WV_k,\quad Y_{k+1}=WY_k+2tCV_k.
$$

A path with $j$ forward marks contributes $j$ times to $Y$, once for each possible distinction. Write $H$ for the entry at the empty state and $S$ for the sum over all singleton entries. Use the natural-number polynomials

$$
 A_k=S(Y_k)H(V_k),\qquad B_k=S(V_k)H(Y_k),\qquad R_k=H(V_k)^2.
$$

At total degree $i$, $A_k$ counts distinctions on the singleton walk and $B_k$ counts distinctions on the empty walk. $R_k$ counts pairs with two empty starts and no distinction. For a nonnegative integer $d$, [Fail](AccumPairs.lean) is the strict integer comparison

$$
 2(d+1)[t^i] B_k > 2(d+1)[t^i] A_k + d[t^i] R_k.
$$

If the density returns to positive values, then for all sufficiently large $n$, **for each** $d$, for every sufficiently large $k$, some $i\le2k$ satisfies this comparison. In particular the choice of $d$ in the sufficient test can depend on $n$. Taking $d=0$ gives the simpler average-count test.

## Why the slope appears

Take a positive root $t$ of the signed charge $D$ with positive unit kernel vector $u$. Put $\sigma=\langle u,\Gamma u\rangle$ for the expectation of the direction in $t$. With $\lambda=1+n(2+t)^2+(t-1)^2$, the [limit theorem](AccumReturn.lean) is

$$
 \lim_{k\to\infty}\lambda^{-2k}
 \big[2(d+1)(A_k-B_k)+dR_k\big]\!(t)
 =\big[(d+1)\sigma-1\big]\,\langle u,\mathbf1\rangle^2 H(u)^2.
$$

The [increasing sequence of roots](../turn/README.md) forced by a return has $\sigma\le0$. At these roots the right side is strictly negative even when $\sigma=0$. Since $t>0$, a negative value requires a negative coefficient.

For the proof let $P=W/\lambda$, $J=uu^\top$, $M=4C/\lambda$, and write $F$ for the [forward-move involution](../arrow/ArrowShift.lean). Define

$$
 L_k=\sum_{j=0}^{k-1}P^j M P^{k-1-j}.
$$

The [commutator identity](AccumCommutator.lean) gives $DL_k-L_kD=P^kF-FP^k$. In particular

$$
 DL_{2k}=(P^kF-FP^k)P^k + L_k D P^k + D P^k L_k .
$$

[Power convergence](AccumPowers.lean) gives $P^k\to J$. The [rate estimate](AccumRate.lean) uses $DJ=0$ and a fixed $m$ with $\lVert P^m-J\rVert\le1/2$ to show $k\lVert DP^k\rVert\to0$. The [linear bound](AccumWord.lean) on $\lVert L_k\rVert$ makes both error terms vanish. [AccumLimit](AccumLimit.lean) extends the resulting limit $DL_k\to(JF-FJ)J$ to odd lengths as well.

Use $x=P^k\mathbf1=\lambda^{-k}V_k$ and $y=L_k\mathbf1$, so $t y=2\lambda^{-k}Y_k$. The empty row gives

$$
 t\big[S(y)H(x)-S(x)H(y)\big]=H(Dy)H(x)-H(Dx)H(y).
$$

The last term vanishes in the limit by the same rate estimate. For the first, $H(Fu)=H(u)$ and $\langle u,Fu\rangle=\sigma$. This yields the [difference limit](AccumOdds.lean) with factor $\sigma-1$. Adding the reference term gives the stated formula. The proof takes the limit of the whole sum over positions and needs no interchange of an infinite sum and a limit.

## Integer checks

The [run log](records/counts.log) records 249,073 comparisons at $d=0$ across cuts of 1 through 22 bits. Of these, 244,909 favored the singleton and 4,164 tied. All ties were at $i=0,1$. The summed comparison passes even at the one-bit exception to the [fixed-position test](../arrow/README.md#integer-checks). These checks are separate from Lean and do not settle unbounded lengths.

The experiment packs polynomial coefficients into binary blocks. At maximum length $L$, each of the four counts has sum of coefficients bounded by $nL(1+10n)^L$ from the maximum row sum at $t=1$ and the number of possible distinctions. The block base exceeds the square of this bound, so multiplication also has no carries across blocks. The checks include degree bounds, low-degree counts, limits on the number of distinctions, and independent evaluations of both products at $t=1$.

## Verification

The [audit](AccumAudit.lean) covers 52 theorems. The [kernel replay](records/replay.log) covers 674 declarations across 63 modules against the base library. Follow the [base build instructions](../../README.md#verify-the-proofs) with the pinned toolchain. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/accum/check.py
nice -n 10 python3 -B extensions/accum/experiment.py \
  1:144 2:144 3:144 4:144 5:144 6:144 7:144 8:144 9:128 10:112 11:104 \
  12:96 13:88 14:80 15:72 16:64 17:54 18:44 19:32 20:22 21:14 22:9
~~~

The checker accepts `--lake` for a separate directory with the same prerequisite outputs. Running the experiment without arguments uses three small examples.
