# Orthogonal pairs of site vectors at a cut root

[Orthogonality](PrefixVectors.lean) · [Local bounds](PrefixLocal.lean) · [Derivative estimate](PrefixProjection.lean) · [Size bounds](PrefixControl.lean) · [Verification](records/replay.log)

For $n$ free bits and $N=n+1$ sites, let $u$ be a positive unit vector with $D_n(t)u=0$ for $t>0$. We use the [cut convention](../turn/README.md) $t=1/\alpha-2$. The derivative of the cut charge is $\Gamma_n$. Controlling $\langle u,\Gamma_n u\rangle$ at interior roots would settle the single transition question.

Lean proves a bound for this signed derivative using three numbers computed from partial charges. The last step, establishing that the estimate forces a positive sign for arbitrarily large sizes, is open.

## Decomposition of a unit link

Use $X_i$ for the flip of bit $i$, $Z_i$ for its sign, and put $Z_{-1}=X_n=I$. Write $P_i=Z_0\cdots Z_{i-1}$ and $g=1+t$. With zero-based indices define

$$
\gamma_i=P_i X_i,\qquad A_i=\sum_{j=0}^i (g-Z_{j-1})\gamma_j,\qquad
\eta_i=P_i X_{i+1}\quad (i<n).
$$

The [block recursion](PrefixChain.lean) gives $D_n=A_n-\gamma_n$ and $\Gamma_n=\sum_{i=0}^n\gamma_i$. Put $e_i=\gamma_i u$, $p_i=A_i u$ and $w_i=g e_i-p_i$. Then

* $p_0=t e_0$ and $p_n=e_n$.
* The spans of $(e_i,p_i)$ and $(e_j,p_j)$ are orthogonal whenever $i\ne j$. For $i<j$, both operators at $i$ anticommute with $\gamma_j$ and with $D_n-A_j$. The identity $(D_n-A_j)u=-p_j$ supplies the second vector at $j$.
* The unit vector $\eta_i u$ is the sum $p_i+w_{i+1}$ of two [orthogonal components](PrefixMoment.lean).

## Local quantities

Define $b_i=\langle e_i,p_i\rangle$, $c_i=\|p_i\|^2$. The unit link identity gives

$$
c_{i+1}+c_i=2g b_{i+1}-(2+t)t.
$$

For interior $i$, the three [commuting involutions](PrefixCommute.lean) $\gamma_i,\eta_{i-1},\eta_i$ have pairwise correlations $g-b_i,b_i,g b_i-c_i$, respectively. The [nonnegative squared norm](PrefixTriangle.lean) of $(\gamma_i-\eta_{i-1}-\eta_i+\gamma_i\eta_{i-1}\eta_i)u$ gives $g b_i-c_i\ge t$. Combining this with the endpoint formulas and Cauchy–Schwarz yields

$$
t\le b_i\le 1,\qquad b_i^2\le c_i\le g b_i-t,\qquad
4t c_i\le g^2 b_i^2.
$$

In particular $c_{i+1}\le c_i+t^2$, so $1-(n-i)t^2\le c_i\le(i+1)t^2$. The endpoints imply $N t^2\ge 1$.

## A bound on cancellation

All sums below are over $0\le i\le n$. Put $a_i=\langle u,p_i\rangle$ and

$$
S=\sum_i\frac{a_i b_i}{c_i},\qquad
W=\sum_i\frac{a_i^2}{c_i},\qquad
L=\sum_i\left(1-\frac{b_i^2}{c_i}\right).
$$

Here $W$ is the squared norm of the projection of $u$ onto the span of the $p_i$. The same projection of $\Gamma_n u$ has inner product $S$ with $u$, and its discarded part has squared norm $L$. [Lean proves](PrefixProjection.lean)

$$
\left(S-\langle u,\Gamma_n u\rangle\right)^2\le (1-W)L,\qquad
W\le 1,\qquad 0\le L\le N\frac{(1-t)^2}{(1+t)^2}.
$$

The proof first uses [Pythagoras](PrefixPythagoras.lean) on the vectors $f_i p_i-h e_i$. For every real $h$ and every sequence $f_i$,

$$
\sum_i\left(2f_i(a_i+h b_i)-f_i^2 c_i\right)\le 1+N h^2+2h\langle u,\Gamma_n u\rangle.
$$

This is a [test without division](PrefixWitness.lean). A choice of $h>0$ and $f_i$ making the left side greater than $1+N h^2$ forces a positive sign. Optimizing each $f_i$ and bounding the resulting quadratic in $h$ proves the estimate, including the case $L=0$.

By [single_of_center](PrefixProjection.lean), it suffices that at arbitrarily large sizes, every positive root strictly between the first and last positive roots and every corresponding positive unit kernel vector satisfy $S>0$ and $S^2>(1-W)L$. This uses the [interior root theorem](../turn/TurnTest.lean) and requires no hypothesis on multiplicity. The local estimates alone give no lower bound of the required strength on $S$.

## Verification

The [audit](PrefixAudit.lean) checks all 103 theorems in this extension. The [kernel replay](records/replay.log) covers 271 declarations in 25 modules, including the dependencies on the direction matrix and the interior root sequence. From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/prefix/check.py
~~~
