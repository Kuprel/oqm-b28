# An insertion position proportional to the cut size

[Main theorems](LinearReturn.lean) · [Propagation](LinearMass.lean) · [Finite estimate](LinearAdvance.lean) · [Kernel replay](records/replay.log)

Suppose the energy density returns to a positive value between the first zero and $1/2$. Then there is one $c>0$ such that, for all sufficiently large $n$, a cut of $n$ bits admits an interior positive root $c\le t\le1$ and a position $k>0$ satisfying

$$
 n<8(k+1)^2,\qquad
 k+1>\frac{c n}{13\exp(35(1-\log(c)/3))}.
$$

At that position [inserting a forward move](../arrow/README.md) must strictly reduce the singleton fraction for every sufficiently long even suffix. The two bounds hold at the **same** position. The first is the [square-root bound](../latepos/README.md). The second improves the order as $n$ tends to infinity for each fixed $c$. Its coefficient is very small even at $c=1$.

[LinearPass.single](LinearReturn.lean) gives the corresponding sufficient test. For every $c>0$, one can restrict the comparison to positions satisfying both bounds at the specified roots, on an unbounded sequence of sizes. At each position one needs an unbounded sequence of even suffix lengths on which the fraction does not decrease. This remains an open comparison. The theorem allows some losses at earlier positions.

## Propagating single flips

Take the positive normalized vector $u$ with $Du=0$, so $Wu=\lambda u$ with $\lambda=1+n(2+t)^2+(t-1)^2$. Let $X_i$ flip bit $i$ and $J_i=X_iX_{i+1}$, with flips past the end interpreted as the identity. Put

$$
 Y=\sum_{i=0}^n X_i u,\qquad K=\exp(35(1-\log(c)/3)).
$$

The extra summand $X_nu=u$ gives an exact initial value. By the vacuum row of $Du=0$, we have $tY_\varnothing=u_\varnothing$ independently of the number of bits.

The [adjacent-flip bound](../logratio/README.md) gives $J_i u\le K u$ entrywise. Only the term controlled by bit $i$ can fail to commute with $X_i$. Thus [moving a flip through one step](LinearStep.lean) gives

$$
 W X_i u\le X_i Wu+8X_i u+4X_iJ_{i+1}u
 \le(\lambda+12K) X_i u.
$$

[Summing](LinearSpread.lean) gives $WY\le(\lambda+12K)Y$. Also, the [local commutator bound](../latepos/ReachDrift.lean) for the [one-sided involution](../arrow/ArrowShift.lean) $F$ gives $|[F,W]u|\le40 K Y$ [entrywise](LinearLocal.lean).

## Finite estimate

Use $v_j=W^j e_\varnothing$, $f_j=\lambda^{-j}\langle v_j,Fu\rangle$ and $g_j=\lambda^{-j}\langle v_j,Y\rangle$. Then $f_0=t g_0=u_\varnothing>0$. [The two estimates](LinearMass.lean) give

$$
 \lambda(g_{j+1}-g_j)\le12K g_j,\qquad
 \lambda(f_j-f_{j+1})\le40K g_j.
$$

Suppose $13Km\le tn$. Since $\lambda>4n$ and $0<t\le1$ we have $t(\lambda-12Km)>40Km$. For $0\le j\le m$ the quantity

$$
 (\lambda-12Km)f_j-40K(m-j)g_j
$$

starts positive and is [nondecreasing](LinearAdvance.lean). Hence $f_m>0$.

In the [increasing chain of roots](../turn/README.md) forced by a return, choose its first member as $c$. At every cut in the chain use the larger of the two integer lower bounds on $k$ as $m$. The estimate just proved or the square-root estimate gives $f_m>0$, whereas the even subsequence has nonpositive limit. Some step from $k$ to $k+1$ with $k\ge m$ must therefore decrease $f$. The [insertion identity](../arrow/ArrowCompare.lean) gives the strict loss for all sufficiently long even suffixes.

## Verification

The [audit](LinearAudit.lean) covers 39 theorems. The [kernel replay](records/replay.log) covers 912 declarations across 80 modules against the base library. Follow the [base build instructions](../../README.md#verify-the-proofs) using the pinned toolchain. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/linear/check.py
~~~

The checker accepts `--lake` for a separate directory with the same prerequisite outputs.
