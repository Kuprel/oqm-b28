# Occupied branches and the slope at an arbitrary cut

[Total](MarkedOverlapBasis.lean) · [Fixed suffixes](MarkedOverlapTail.lean) · [Two roots](MarkedOverlapPair.lean) · [Reflection](MarkedOverlapJump.lean) · [Centering](MarkedOverlapCenter.lean) · [Criteria](MarkedOverlapMean.lean) · [Replay](records/replay.log)

Let $u$ be a positive unit kernel vector of $D_n(t)$ at $t>0$. Write $P_i=Z_0\cdots Z_{i-1}$, $X_n=I$, $p_i=(I-Z_i)/2$ and $w_i=\langle P_i X_i\rangle_u$. The total slope is $W=\sum_{i=0}^n w_i$. For $i<n$ define

$$
\xi_i=\langle P_i p_i X_{i+1}\rangle_u,\qquad F_j=\sum_{i<j}\xi_i.
$$

The term $\xi_i$ keeps configurations with bit $i$ occupied and flips the following bit. The sign only counts occupied bits strictly before $i$. For $i=n-1$ the summands are signed squares.

## What Lean proves

* The [expansion](MarkedOverlapBasis.lean) gives $tW=w_0+2F_n$. The [deficit theorem](MarkedOverlapTest.lean) shows that $W\le0$ requires $F_n\le-w_0/2<0$ and some $0<i<n$ with $2n\xi_i\le-w_0$.
* The [mixed identity](MarkedOverlapPair.lean) concerns two positive unit vectors $u,v$ at distinct positive roots of the same cut. Let $\xi_i(u,v)$ be the polarization of the quadratic form above. Then $2\sum_i\xi_i(u,v)=-u^\top X_0v<0$. This follows from orthogonality for the affine matrix pencil together with reflection at both endpoints.
* The [reflection law](MarkedOverlapJump.lean) pairs the string $P_iX_{i+1}$ with $P_{n-1-i}X_{n-i}$. Consequently $w_{i+1}+2\xi_i=w_i+2\xi_{n-1-i}$. Telescoping gives a choice of any center $j$ and then a weighted sum

$$
 tW=w_j+2F_j+2F_{n-j},\qquad ((n+1)t-1)W=4\sum_{i<n}(n-i)\xi_i .
$$

In particular, at $n=2m$ it is enough to control the first half and the central slope. The theorem `single_even` reduces the periodic single-transition claim to $w_m+4F_m>0$ at all interior roots for arbitrarily large even $n$. The theorem `single_odd` uses $w_m+4F_m+2\xi_m>0$ at $n=2m+1$.

## A sufficient sign condition

In each term with $i+1<n$, fix the bits $z$ to the right of the two selected bits. The [conditional test](MarkedOverlapTail.lean) uses

$$
\sum_{a\in\{0,1\}^i} (-1)^{|a|} u(a,1,0,z)u(a,1,1,z) .
$$

Twice the sum of these quantities over $z$ equals $\xi_i$. Nonnegativity for every such choice and for the terminal signed square sum would suffice by [single_suffix](MarkedOverlapTest.lean). This is a different comparison from the [four-term conditional average](../tailnegative/README.md). The required signs at unbounded lengths remain open.

## Reproduction

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/markedoverlap/check.py
~~~

The checker builds the dependencies and seven modules, audits 44 statements and replays 136 declarations.
