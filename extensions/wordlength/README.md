# A bound for every pair of short products

[Main inequality](WordLengthPair.lean) · [Both alphabets](WordLengthMix.lean) · [Iteration](WordLengthWord.lean) · [Single letter](WordLengthLetter.lean) · [Walsh estimates](WordLengthDot.lean) · [Kernel replay](records/replay.log)

Use the [two integer matrices](../powerwords/README.md) $A_n,B_n$. On $n>0$ free bits let $x$ be the result of a word applied to $\delta_0$ and $y$ the result of another word applied to the all-ones vector. The words can have different lengths and use different letters. Count the number of occurrences of $A_n$ and $B_n$ in the **two words combined**, denoted by $a,b$.

Lean proves for $0\le i\le n$ and every single flip $X_j$, with $X_j=I$ for $j\ge n$, that

$$
 n\,x^\top P_i X_j y \ \ge\ (n-4a-2b)\,x^\top y,\qquad P_i=\prod_{k<i}Z_k .
$$

In particular the signed bond $P_iX_{i+1}$ has a nonnegative pairing when $4a+2b\le n$. With total length at most $n/4$ both words can use any two fixed nonnegative mixtures of $A_n,B_n$, independently on each side. This includes the second alphabet $250A_n+49B_n,25A_n+9B_n$.

## What controls the loss

The [bit expansion](WordLengthSums.lean) gives

$$
 A_n=I+4\sum_{k<n} C_k,\quad
 B_n=\sum_{k<n}(I+Z_k+X_k X_{k+1}).
$$

Here $C_k$ flips $k+1,k+2$ if bit $k$ is occupied, ignoring any bits beyond the boundary. Both matrices preserve nonnegativity in the ordinary coordinates and after the [ordinary Walsh transform](WordLengthImage.lean) $H$. In particular if $|Hw|\le Hv$ then $|HA_n w|\le HA_n v$, and likewise for $B_n$. Any bit translation of $v$ satisfies the hypothesis when $Hv\ge0$. For the two starting vectors and all word outputs these estimates imply

$$
 x^\top A_n y\ge (2n+1)x^\top y,\qquad
 x^\top B_n y\ge n\,x^\top y.
$$

To bound the signed pairing, move the prefix sign back through the first word to the empty configuration. Then move the flip through the second word to the constant vector. Each of the two operators fixes its corresponding starting vector. A [prefix sign](WordLengthSign.lean) commutes with all terms except the pair crossing the prefix boundary. A [single flip](WordLengthFlip.lean) commutes with all terms except the term controlled by that bit. In the first passage the other vector may carry a translation. Its transformed absolute value remains bounded by the transform without the translation. Thus the loss at one letter is at most eight times the unsigned pairing with that letter removed for $A_n$, or twice for $B_n$. The displayed growth estimates give the stated additive cost after normalization.

## Scope

An actual return to positive density would force strictly negative pairings of [arbitrarily long products](../powerwords/README.md) at each sufficiently large size. The bound here excludes the short products uniformly over all sizes. It leaves open the sign at unbounded product lengths for fixed size.

## Reproduction

With the base library and the dependencies through [Interval98](../interval98/README.md) built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/wordlength/check.py
~~~

The checker rebuilds its dependencies, audits 114 statements and replays 195 declarations across 15 new modules.
