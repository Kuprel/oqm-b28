# How reflection pairs partial charges

[Operator identity](FrontMirrorPair.lean) · [Sum rule](FrontMirrorSum.lean) · [Root identities](FrontMirrorRoot.lean) · [Transition test](FrontMirrorTest.lean) · [Axiom audit](FrontMirrorAudit.lean) · [Replay](records/replay.log)

At a positive cut root, the sign of the total derivative equals the sign of a sum of averages of partial charges. This identity holds at every length. The endpoints give a strictly positive contribution, so the interior sum can be slightly negative and still give a positive derivative.

## The identity

Use the [partial charges](../prefix/README.md) $A_i$ on $n$ free bits and the [orthogonal reflection](../reflectcut/README.md) $W$. Thus $A_i$ includes the terms through site $i$, starting at site zero. The right boundary term in $D=A_n-\gamma_n$ is separate. Set $g=1+t$. For any vector $x$ and $0\le i\le n$,

$$
W A_i x = D W x + (g\gamma_{n-i}-A_{n-i}) W x.
$$

To see this, the link $\eta_i=P_i X_{i+1}$ is sent to $\eta_{n-1-i}$. The difference $A_{i+1}-A_i=g\gamma_{i+1}-\eta_i$ gives the induction step. The proof only uses the two branches of the [Walsh transform](../reflectcut/ReflectCutWalsh.lean).

For a positive unit ground vector $u$ with $Du=s u$, put $a_i=u^{\mathsf T} A_i u$ and $w_i=u^{\mathsf T}\gamma_i u$. Since $Wu=u$, summing the reflected pairs gives

$$
a_i+a_{n-i}=s+g w_i,\qquad
2\sum_{i=0}^{n} a_i=(n+1)s+g\, u^{\mathsf T}\Gamma_n u.
$$

At $s=0$ reflection also sends the vector $A_i u$ to $g\gamma_{n-i}u-A_{n-i}u$. Consequently the component of $A_i u$ perpendicular to $\gamma_i u$ has the same squared norm at the reflected position. The two parallel coefficients sum to $g$.

## The remaining inequality

For $n>0$ at a root, $a_0=t w_0$ and $a_n=w_0$, with $w_0>0$. Thus a positive derivative is equivalent to

$$
\sum_{i=1}^{n-1} a_i > -(1+t)w_0 .
$$

[Theorem single](FrontMirrorTest.lean) shows that it suffices to prove this inequality on an unbounded sequence of lengths at every root strictly between the first and last positive roots. A second transition would force the reverse weak inequality at some such root on **every sufficiently long cut**, with $a_i<0$ for some interior index. Each $a_i$ averages over the full vector. There is no assumption about its sign after conditioning on a particular tail. The inequality at arbitrarily large sizes remains open.

## Reproduction

With the base Lean library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/frontmirror/check.py
~~~

The checker rebuilds dependencies, audits 29 statements and replays 53 declarations across six modules.
