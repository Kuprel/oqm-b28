# Reducing the transition problem to longer separations

[Eventual coverage](KinkRangeUniform.lean) · [Main theorems](KinkRangeTest.lean) · [Audit](KinkRangeAudit.lean) · [Replay](records/replay.log)

Write $p$ for the least coupling in $[0,1/2]$ at which the thermodynamic ground-state energy density vanishes. Let $a_n,b_n$ be the first and last positive roots of the cut with $n$ free bits. Write $K,A,B$ for the three terms in the [kink identity](../kink/README.md).

If there is a positive-density point between $p$ and $1/2$, then **at every sufficiently large length** there is a root $t\in(a_n,b_n)$ with positive unit kernel vector $u$ for which

$$
0.098\le t\le0.18,\qquad 0<K(u)-3A(u)\le -B(u).
$$

The [interval bounds](../interval98/README.md) give $a_n>0.098$ for all $n$ and $\lim b_n<798/4601<0.18$. Thus every sufficiently large cut has its whole open interval $(a_n,b_n)$ within the scope of the [adjacent estimate](../kinklocal/README.md). The necessity proof combines that estimate with the existence of a root with nonpositive slope under the hypothesis of a second transition.

The theorem `single` shows that it suffices to prove $B\ge0$ at the interior roots for an unbounded sequence of lengths. Even some negative values of $B$ would be compatible with the desired conclusion. The theorem `single_of_slack` only needs the displayed obstruction to be absent at arbitrarily large lengths. Both criteria still require proof of their hypotheses.

## Reproduction

After building the base library and the [interval through 49/500](../interval98/README.md) with its prerequisites, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/kinkrange/check.py
~~~

The checker rebuilds the four-bit argument, audits five statements and replays 11 declarations across two modules.
