# A neighboring-cut test using one branch

[Identity](TurnFlowPair.lean) · [Operator bound](TurnFlowSquare.lean) · [Exceptional sizes](TurnFlowSurge.lean) · [Linear certificate](TurnFlowWitness.lean) · [Weighted criterion](TurnFlowSeries.lean) · [Replay](records/replay.log)

Suppose the cut on $n$ free bits has a positive unit kernel vector $u$ at $t>0$ and the next cut has such a vector $v=(x,y)$ at $r>t$. The branch $y$ has the new bit occupied. Let $a=u^\top y>0$, $N=n+1$, $T=X_0$, $G=\partial_t D_n(t)$, $B_r=D_n(r)+2T$ and $M=B_0D_n(0)$.

## Exact spacing and loss

The two equations for the next kernel give $D_n(r)x=-r y$ and $B_r y=r x$. Pairing them with $u$ and $D_n(0)u$ eliminates $x$ and gives

$$
 (r-t)(Mu)^\top y=rt\big(N(r-t)+r\big)a.
$$

The [square estimate](TurnFlowSquare.lean) uses $D_n(0)^2u\le(4n+1)u$ component by component. Hence

$$
 (Mu)^\top y\le(4n+1)a-2t(TGu)^\top y .
$$

A gap in the zero set forces [an increasing sequence of interior roots](../turn/README.md), one at every sufficiently large size. Along this sequence the increments have finite sum and $t$ stays above a positive constant. For any fixed $K\ge0$, except on a set of sizes with finite harmonic sum, Lean proves that the following inequalities hold together at consecutive interior roots with nonpositive slopes

$$
 (Mu)^\top y>(4+2K)Na,\qquad (TGu)^\top y<-KNa.
$$

## Certifying a bound

Let $W$ denote the [orthogonal reflection](../reflectcut/README.md). The allowed $y$ satisfy $y\ge0$, $B_r y\ge0$, and $|W(ry)|\le W(B_r y)$. The [certificate](TurnFlowWitness.lean) uses vectors $a_0,w,z$ satisfying the linear inequalities

$$
 a_0\ge0,\qquad Ww\ge|Wz|,\qquad
 B_r(a_0+w)+r z\le TGu+KNu.
$$

Taking the inner product with $y$ proves $(TGu)^\top y\ge-KNa$. This excludes the required loss. The [test](TurnFlowTest.lean) quantifies over interior parameter pairs and over shorter kernel vectors with nonpositive slopes. It does not require computing the next kernel vector.

The theorem `single_sparse_certificate` allows the bound to grow. It suffices to give the certificates with constants $K_n\ge0$ on a set $S$ of sizes such that

$$
 \sum_{n\in S}\frac1{(4+2K_n)(n+1)}=\infty.
$$

A construction with this coverage remains open.

## Reproduction

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/turnflow/check.py
~~~

The checker rebuilds the dependencies and six modules, audits 32 statements and replays 51 declarations.
