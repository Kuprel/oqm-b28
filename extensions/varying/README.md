# Mark fractions that vary with the walk length

[Conditioning theorem](MovingProfile.lean) · [Uniform convergence](MovingUniform.lean) · [Interval theorem](MovingWindow.lean) · [Integer tests](MovingTest.lean) · [Replay](records/replay.log)

At a fixed cut with $n>0$ free bits, take two [walks](../accum/README.md) with $k$ steps each. One starts empty and the other starts at a singleton, summed over all choices. Condition on a total of $i$ marked steps. The numbers $A_i,B_i$ count choices of a distinguished forward mark on the singleton and empty paths, respectively. The number $Z_i$ counts pairs with no distinction.

## A limit for the conditional mean

Let $k$ tend to infinity and suppose $i/(2k)$ tends to any $x$ strictly between zero and one. There is no assumption about how fast the fractions approach $x$, or about the denominators used. The count $Z_i$ is eventually positive. [Theorem converges](MovingProfile.lean) gives

$$
 \frac{B_i-A_i}{Z_i}\ \longrightarrow\
 h_n(x)=\frac{1-u^\top\Gamma u}{2R}.
$$

Here $u$ is the positive unit mode at the unique positive radius $t$ with $t\lambda_n'(t)/\lambda_n(t)=x$, where $\lambda_n$ is the Perron eigenvalue of the walk. The matrix $\Gamma$ is the direction of the signed charge. The number $R$ is the sum of the singleton entries of $u$ divided by its empty entry. [Existence](MovingRange.lean) and [continuity of the inverse](MovingInverse.lean) hold on the entire open unit interval.

[Theorem uniform](MovingUniform.lean) shows that on each compact subset of $(0,1)$ the error from $h_n(i/(2k))$ tends uniformly to zero. The threshold can depend on the cut.

## Why this matters for B28

Fix any integer allowance $d\ge0$. An index fails if $B_i>A_i+d Z_i$. Suppose the energy density becomes positive somewhere above its first zero. There would be a mark fraction $q$ strictly between $98/1049$ and $7973/50000$ with the following property in **every** neighborhood of $q$.

* There is a nonempty open interval of fractions inside that neighborhood. For all sufficiently large cuts $n$, there exists a length threshold $K(n)$ such that **every** index in the interval fails at **every** length $k\ge K(n)$. [Theorem forced](MovingWindow.lean) gives this order of quantifiers.
* One integer $B>0$ works at all those cuts. At every sufficiently large length there are at least $k/B$ [consecutive failing indices](MovingRows.lean), all of which still fail upon multiplying the length and index by any common positive integer.

The [fixed-fraction theorem](../fixedfraction/README.md) allowed the threshold to depend on the fraction. The [all-length theorem](../bandlocal/README.md) allows an interval depending on the cut and an allowance growing as a multiple of the logarithm of the cut size.

## Two sufficient tests with integers

Use the grid with cells $[s/(2N),(s+1)/(2N)]$ strictly inside $(98/1049,7973/50000)$. Fix one $d$ for the whole test. An index in the cell passes if

$$
 sk\le Ni\le(s+1)k,\quad k>0,\qquad B_i\le A_i+d Z_i .
$$

Either of these hypotheses would suffice to prove one transition.

1. [Moving samples](MovingTest.lean). For every minimum cut size $M$, take arbitrarily large $N$. In each cell choose a cut $n\ge M$. Find passing indices in that cell at arbitrarily large lengths at the chosen cut. Each index, fraction and length can change from one comparison to the next.
2. [Length bounds depending on the cut](MovingTest.lean). For every $M$ and every function $K$ from cut sizes to nonnegative integers, take arbitrarily large $N$. In each cell find just one passing example at some $n\ge M$ and $k\ge K(n)$. The cut may depend on the function and the cell.

The [obstruction](MovingCells.lean) actually gives a positive fraction of consecutive blocked cells with a common cut threshold. The [row test](MovingRows.lean) works with long runs of indices instead of cells. Establishing one of the tests at unbounded sizes remains open.

## Proof and verification

The [arc estimates](MovingArc.lean) use the same decay constants at all radii near a given positive radius. The [quadratic corrections](MovingCorrect.lean) to the leading projection vary continuously. This gives [centered powers](MovingPowers.lean) and the [signed Gaussian limit](MovingSigned.lean) at varying radii and lengths. A common [integrable bound](MovingEnvelope.lean) permits [Fourier inversion](MovingIntegral.lean). Applying the [local limit](MovingLocal.lean) at allowances zero and one and subtracting gives a positive limiting denominator in [the ratio proof](MovingRatio.lean). Choosing the exact radius for each fraction removes the rounding error. Compactness gives uniformity.

The [audit](MovingAudit.lean) covers 66 statements. Independent kernel replay checked 1783 declarations across 211 modules. Follow the [synthesis guide](../synthesis/README.md) through the zero interval at $0.098$ with the pinned Lean version. Then run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/varying/check.py
~~~

Use `--lake` to select another directory containing prerequisite outputs.
