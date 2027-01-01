# The signed contribution through separation two

[Decomposition](KinkNextSplit.lean) · [Window induction](KinkNextWindow.lean) · [Target forms](KinkNextWeight.lean) · [Matrices](KinkNextTables.lean) · [Uniform estimate](KinkNextResult.lean) · [Bulk implication](KinkNextTest.lean) · [Replay](records/replay.log)

Let $n\ge5$ be the number of free bits and $u$ a positive unit vector with $D_n(t)u=0$. For every $49/500\le t\le9/50$, Lean proves

$$
   K-3A+B_2>0 .
$$

The [four-bit bound](../kinklocal/README.md) gives $K-3A>0$. Here we include the signed contribution $B_2$ from all pairs at separation two. Neither inequality implies that $B_2$ itself is positive.

Write $B_{\ge3}$ for the sum of all signed contributions from separations at least three. If the bulk density were positive somewhere between its first zero and $1/2$, then **at every sufficiently large size** one interior root in this same parameter interval would have

$$
  0<K-3A+B_2\le -B_{\ge3}.
$$

The theorem `single` shows that it suffices to prove $B_{\ge3}\ge0$ for all these interior roots at arbitrarily large sizes. The sign of this remaining sum is open.

## Which energy is tested

Use the [orthogonal decomposition](../kink/README.md) of $t\,u^\top G u$, with $G=\partial_t D_n(t)$. The first bit occupied in the ordinary basis fixes the start of a pair. A minus sign in the $X$ basis followed by only plus signs fixes the end. Let $A$ be the squared mass at separation one, and $K$ the squared mass on the remaining constant directions, including the empty configuration.

After fixing the first occupied bit, average over the last bit until at most two bits remain, weighting the result by two at each stage. Write $T_r$ for the first flip on $r$ remaining bits and $T_0=1$. The final quadratic form has matrix $2T_r+D_r(0)$. With two bits, in order of increasing binary address with the first bit least significant, this is

$$
 \begin{pmatrix}
 -1&2&0&0\\
 2&1&0&-2\\
 0&0&-1&2\\
 0&-2&2&1
 \end{pmatrix}.
$$

Adding these values over all possible first occupied bits and the squared empty amplitude gives precisely $K-3A+B_2$. The discarded parts give $B_{\ge3}$, with no cross terms.

## A certificate on one segment

The [same two ways to shorten a window](../kinkwindow/README.md) work with a potential on two five-bit vectors, applied to a six-bit window. The [maps](KinkNextMaps.lean) at $1000t=98,180$ use $4000$ as the scale for the input operators and $10^9$ as the denominator for the potential. The unnormalized reflection is divided by four in every block. All entries in the tables are integers.

The [left](KinkNextLeft98.lean) and [right](KinkNextRight98.lean) blocks have 32 coordinates each. The [interior](KinkNextCore98.lean) has 128. In each block the matrices at the two endpoints interpolate linearly. The [packed matrix test](../packform/README.md) certifies all four cubic coefficients for that block by subtracting an integer square and checking strict diagonal dominance. This proves the inequalities throughout the segment. [Summation](KinkNextWindow.lean) cancels the intermediate values of the potential.

## Reproduction

With the base library and the dependencies through [Interval98](../interval98/README.md) built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/kinknext/check.py
~~~

The checker audits 72 statements and replays 324 declarations in 14 new modules. Allow at least 30 GiB of available memory for the interior calculation.
