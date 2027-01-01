# A bound using both word lengths

[Main inequality](WordFractionPair.lean) · [Combined length](WordFractionTotal.lean) · [Unequal lengths](WordFractionLong.lean) · [503 sites](WordFractionSample.lean) · [Replay](records/replay.log)

Take $n\ge3$ free bits on a cut of $n+1$ sites. Use any words of lengths $j,k$ in the [two matrices](../powerwords/README.md) $A_n,B_n$. Start the first word at the empty configuration and the second at the constant vector, giving outputs $x,y$. Write $P_i=\prod_{a<i} Z_a$ and set $X_m=I$ if $m\ge n$. Lean proves for all $0\le i\le n$ and $m\ge0$ that

$$
x^\top P_i X_m y \ \ge\ (\theta^j+\theta^k-1)x^\top y,\qquad
\theta=\frac{2n-1}{2n+7}.
$$

For the bond $m=i+1$, this gives nonnegativity for **either alphabet** whenever $\theta^j+\theta^k\ge1$. The two sides may even use different nonnegative mixtures of the original letters.

## How long the words can be

* The simpler condition $j+k\le (\log 2)n/2$ suffices, with natural logarithms. This raises the [previous uniform threshold](../wordlength/README.md) from $0.25n$ to about $0.34657n$. The earlier estimate can still be stronger for words with many $B_n$ letters.
* For $j>0$ it also suffices that $4k\le n\log(n/(4j))$. At fixed $j$ this allows the other word to grow on the order of $n\log n$. Interchanging $j,k$ gives the same result. If either word is empty, the other length is unrestricted.
* For $503$ sites, Lean checks the exact fractions at $n=502$. All totals up to $174$ pass. If one length is at most one, the other can reach $609$.

## Why the two lengths enter separately

The [decomposition of each letter](../wordlength/WordLengthSums.lean) is

$$
A_n=I+4\sum_{a<n} C_a,\qquad
B_n=\sum_{a<n} (I+Z_a+X_aX_{a+1}).
$$

Each term preserves nonnegativity in both the ordinary and Walsh coordinates. Each of $P_i,X_m$ commutes with all except at most one summand of a letter. At each step on the left omit a possible exception for $P_i$. On the right use $X_m$. The retained vectors $x_0,y_0$ satisfy $P_i x_0=x_0$ and $X_m y_0=y_0$. The remainders $x_1=x-x_0$ and $y_1=y-y_0$ are also nonnegative in both coordinates.

For any two vectors nonnegative in both coordinates, the [omitted term](WordFractionCone.lean) of $A_n$ contributes at most eight times their pairing. The retained terms contribute at least $2n-1$ times that pairing. For $B_n$ the corresponding factors are three and $n-1$. Thus [one step](WordFractionLetter.lean) keeps at least the fraction $\theta$, since $(n-1)/(n+2)\ge\theta$ for $n\ge3$. [Iteration](WordFractionWord.lean) gives

$$
x_0^\top y\ge\theta^j x^\top y,\qquad
x^\top y_0\ge\theta^k x^\top y .
$$

In the [four pairings](WordFractionCross.lean), the retained pair contributes $x_0^\top y_0$. Both mixed terms are nonnegative, one by ordinary positivity and the other by Walsh positivity. The last is bounded below by $-x_1^\top y_1$. Subtracting gives the displayed result. For the combined length estimate use $\theta\ge\exp(-4/n)$ and the arithmetic and geometric mean inequality.

A second transition would force negative pairings at arbitrarily large lengths on every sufficiently large cut. The estimate leaves open the case of two unrestricted lengths at fixed $n$.

## Reproduction

After building the base library and dependencies through [Interval98](../interval98/README.md), run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/wordfraction/check.py
~~~

The checker rebuilds dependencies, audits 40 statements and replays 60 declarations across nine new modules.
