# A second zero by weakening one interior bond

[Variable bond](WeakBondMatrix.lean) · [Norm bound](WeakBondBound.lean) · [Ground sign](WeakBondSign.lean) · [Second zero](WeakBondReturn.lean) · [Minimum](WeakBondMinimum.lean) · [Transition test](WeakBondTest.lean) · [Kernel replay](records/replay.log)

Write $t=1/\alpha-2>0$ and let $D=D_n(t)$ be the signed cut on $n$ free bits. Index the bonds by $0\le i<n$ and put $X_n=I$. With $P_i=Z_0\cdots Z_{i-1}$ set

$$
 J_i=P_i X_{i+1},\qquad A_i=D+J_i,\qquad D_i(h)=A_i-hJ_i .
$$

Thus $D_i(1)=D$ and $D_i(0)$ removes the interaction on bond $i$. Lean proves the following implication. If the periodic ground energy density becomes positive again above the first zero, then **at every sufficiently large size** there must be a positive root $t$ strictly between the two extreme cut roots and a bond $0<i$ with $2i<n$ such that

$$
 \det D_i(h)=0\quad\text{for some}\quad \sqrt{2}\,t\le h<1 .
$$

Moreover, the same matrix $J_iA_i$ has strictly positive unit eigenvectors $u,v$ at the distinct eigenvalues $1,h$ with $u^\top J_i v=0$. The theorem `single` gives the single-transition claim if the displayed determinant condition can be excluded at arbitrarily large sizes. This exclusion is open.

## Locating the bond

At a positive unit kernel vector $u$ for $D$, set $k_i=u^\top J_i u$ and $w_i=u^\top P_i X_i u$. The [bond sum](WeakBondMinimum.lean) is

$$
 2w_0+\sum_{i<n}k_i=(1+t)\sum_{i=0}^n w_i .
$$

Both $w_0$ and $k_0$ are strictly positive. The [turning roots](../turn/README.md) have a nonpositive sum of field expectations, and [reflection](../markedoverlap/README.md) gives $k_i=k_{n-1-i}$. We may therefore choose a minimizing bond on the left with $k_i<0$ and

$$
 (n-2)k_i\le -2(w_0+k_0).
$$

## Why the second zero lies in this interval

At the two ends of the removed bond, write $\gamma_j=P_jX_j$. The [two field inequalities](WeakBondPair.lean) give $(A_i x)^\top \gamma_j x\ge t\|x\|^2$ for $j=i,i+1$. The two field vectors are orthogonal and have norm $\|x\|$. Expanding the square of $A_i x-t(\gamma_i+\gamma_{i+1})x$ gives $\|A_i x\|^2\ge2t^2\|x\|^2$. As $J_i$ preserves norms, a zero at strength $h$ requires $h^2\ge2t^2$.

The [block square](WeakBondSite.lean) and [prefix induction](WeakBondLift.lean) preserve connectivity and nonpositive off-diagonal entries for $0<h\le1$. Below the threshold, increasing $t$ by one encounters no zero, and the vacuum row at the new parameter forces positive signed ground value. Hence this sign is already positive at $h=t$ when $0<t<1$.

For a positive unit ground vector $v_h$ with $D_i(h)v_h=s_h v_h$,

$$
 (1-h)u^\top J_i v_h=s_h u^\top v_h .
$$

The mixed expectation is negative at $h=1$ and positive at $h=t$. Compactness and uniqueness of the positive unit ground vector give an intermediate zero of this expectation and therefore of $s_h$.

## Reproduction

With the base library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/weakbond/check.py
~~~

The checker rebuilds the dependencies and nine modules, audits 35 statements and replays 66 declarations.
