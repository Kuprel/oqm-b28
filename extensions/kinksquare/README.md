# A necessary loss of mass for a second transition

[Mode calculations](KinkSquarePin.lean) · [Squared norm](KinkSquareSplit.lean) · [Longer separations](KinkSquareBound.lean) · [Mass threshold](KinkSquareLoss.lean) · [Transition tests](KinkSquareTest.lean) · [Replay](records/replay.log)

Take a positive unit vector $u$ in the kernel of the signed cut $D_n(t)$ at $t>0$. Put $d=(n+1)t^2$, $F=-D_n(0)$ and $W=u^\top G u$, where $G$ is the derivative of the cut. In the [orthogonal decomposition](../kink/README.md), $K$ is the squared mass in the constant directions and $A$ is the squared mass in the adjacent alternating directions. The remaining mass is $1-K-A$. Write $B$ for its signed contribution to $tW=K-3A+B$.

## An estimate free of the sign of $B$

Lean proves that $Fu=tGu$ and $\|Fu\|^2=d$. On the first two groups of modes the operator $F$ acts by $1$ and $-3$. The last group has squared norm $d-K-9A$ after applying $F$. Applying nonnegativity of the remaining mass to every $ru+sFu$ gives

$$
 B^2\le(1-K-A)(d-K-9A).
$$

Consequently, if $K\ge3A$ and $W\le0$, then

$$
 K+9A-16KA\le d(1-K-A).
$$

The [four-bit estimate](../kinklocal/README.md) separately gives $K>3A$ for $n\ge3$ and $49/500\le t\le9/50$.

## A family of tests

At a nonpositive slope the following inequality must hold for every $r\ge0$, even without an assumption on $K-3A$.

$$
 (r+1)^2 K+(r-3)^2 A\le r^2+d.
$$

Taking $r=d$ and dropping the second term shows $K\le d/(1+d)$. At least $1/(1+d)$ of the squared norm must lie outside the constant directions. With $t$ fixed this required loss tends to zero as $n$ grows.

The theorem `single_core` proves the interval conclusion if $K>d/(1+d)$ at every interior root for arbitrarily large sizes. The more flexible `single_weights` permits choosing $r$ separately for each root. The theorem `necessary` combines the mass and [centered slope](../markedoverlap/README.md) inequalities at the same witness. Establishing an exclusion for unbounded sizes is still open.

## Reproduction

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/kinksquare/check.py
~~~

The checker builds five modules and their dependencies, audits 38 statements and replays 50 declarations.
