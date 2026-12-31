# Removing marks proves the last twelfth of every row

[Universal estimate](TerminalTwelfth.lean) · [Remaining hypothesis](TerminalMiddle.lean) · [Proof audit](TerminalAudit.lean) · [Independent replay](records/replay.log)

For the [walk on an odd configuration of a ring](../survival/README.md), write $c_{k,j}$ for the total number of length-$k$ paths with $j$ marked steps, summing over all initial and final configurations. Fix any $N\ge3$ sites. Theorem `thirteen` proves

$$
(j+1)c_{k,j+1}<13(k-j)c_{k,j}\qquad(0\le j<k).
$$

Thus the count per choice of the marked positions grows by a factor strictly less than 13 between adjacent indices. As $13(k-j)\le 2k-j$ when $12j\ge 11k$, the [adjacent-count test](../survival/SurvivalOrder.lean) now holds in the last twelfth of every row. The [first six comparisons](../forward/README.md) hold too. The remaining hypothesis of [the single-transition theorem](TerminalMiddle.lean) concerns only

$$
6\le j,\qquad 12j<11k,\qquad k=N^2
$$

for arbitrarily large rings. Whether the test holds there remains open.

## The cost of removing a mark

At an occupied site a marked step flips two bits, just like the ordinary step. At an empty site there is one marked flip and there are two differently labelled marked stays. The ordinary move there stays put. Give the marked moves the following costs.

| Move | Cost |
| --- | ---: |
| Occupied, flip | 2 |
| Empty, either labelled stay | 1 |
| Empty, flip | 0 |

For $1\le m\le k$, let $r$ be the sum of these costs on a path with $m$ marks. Summing over paths gives

$$
\sum r=2(k-m+1)c_{k,m-1}.
$$

Indeed, start with $m-1$ marks and pick an ordinary step. Marking its move gives either one path of cost 2 at that step or two of cost 1 each. [The recurrence for the cost](TerminalTangent.lean) expresses this double count at each starting configuration.

## Two bounds on the same paths

Put $M=2^{N-1}$, $F=MN^k\binom{k}{m}$. For $a\ge0$,

$$
\sum \exp(-ar)\ \le\ F(1+2\exp(-a))^m .
$$

At a marked step the outgoing weights at a chosen site sum to either $\exp(-2a)$ or $1+2\exp(-a)$. Using $1+t-ar\le\exp(t-ar)$ gives

$$
(1+t)c_{k,m}-2a(k-m+1)c_{k,m-1}
\le \exp(t)F(1+2\exp(-a))^m .
$$

Lean proves [this last inequality](TerminalEstimate.lean) directly by [induction on the length](TerminalUpper.lean), changing $t$ by the cost of the step times $a$.

The complementary [lower bound](TerminalLower.lean) is $c_{k,m}\ge Fd^m$ whenever $0<d\le\sqrt 3$. Fix the site sequence and the positions to mark. Assign weight 1 to every initial configuration and propagate the weights. Ordinary moves simply permute the configurations. A marked move at an occupied site swaps weights on a pair. At an empty site it maps the two weights $x,y$ to $2x+y,2y+x$. Their product satisfies

$$
(2x+y)(2y+x)=9xy+2(x-y)^2.
$$

Exactly half the configurations have the chosen site empty. Each marked step therefore multiplies the geometric mean by at least $\sqrt3$. The arithmetic mean dominates the geometric mean. Sum over the choices to get the lower bound. The [formal proof](TerminalWeights.lean) tracks the sum of logarithms of the weights.

## Choice of constants

Take $b=\log(6/5)$, $a=13b$, $t=2mb$. Exact arithmetic gives

$$
1+2\exp(-a)\le 19/16,\qquad
\exp(2b)\cdot19/16<12/7,\qquad (12/7)^2<3.
$$

Thus the upper bound on the linear expression is strictly less than the lower bound on $c_{k,m}$. Subtract $c_{k,m}$ and divide by $2b>0$ to get the stated inequality with $j=m-1$.

## Verification

The Lean namespace is `Theory.KitaevPauli.Ring.Terminal`. The size index in the code is $n=N-3$. The audit checks 34 theorems. The independent kernel replay covers 726 declarations across 54 modules, including 45 prerequisites. No finite table is used.

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/terminal/check.py
~~~
