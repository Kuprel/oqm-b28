# Exact quadratic-form checks by a single evaluation

[Radix](PackFormRadix.lean) · [Matrix actions](PackFormAction.lean) · [Row equality](PackFormCheck.lean) · [Cubic coefficients](PackFormPoint.lean) · [Interpolation](PackFormSegment.lean) · [Kernel replay](records/replay.log)

To certify a strictly positive matrix $H$ given by a sum of products, supply integer matrices $E,R$. The [diagonal dominance test](../kinkmatrix/README.md) requires $R$ to be symmetric with

$$
  2R_{ii}>\sum_j |R_{ij}|.
$$

It remains to check $H-E^\top E=R$. The order of the factors in this calculation lets us avoid explicitly multiplying pairs of dense matrices in Lean.

## One deterministic input

Let $b=2^{96}$. The vector $p_0$ has just one entry, equal to one. Recursively concatenate $p_n$ and $b^{2^n}p_n$ to obtain $p_{n+1}$. Each entry of $p_n$ is a distinct power of $b$. Lean proves that if $|x_i|<b$ and $x^\top p_n=0$, then $x=0$. The low half is divisible by $b^{2^{n-1}}$ and has strictly smaller absolute value. This gives zero for both halves by induction.

For every matrix expression the checker calculates a bound on its largest absolute entry. Addition and subtraction add bounds. Multiplication multiplies the bounds and the inner dimension. If the combined bound for the two matrices being compared is below $b$, equality on $p_n$ proves equality of every row. The checker evaluates products from the right, applying one factor to a vector at each step. No random choices or numerical tolerances enter the proof.

## Application to windows

The theorem `positive` gives strict positivity of the quadratic form at every vector with a positive coordinate. The theorem `conclude` applies cubic interpolation for [window estimates](../kinkwindow/README.md). The potential, the input and the nonnegative coordinates may all have different dimensions. This library proves the verification method independently of the choice of window.

## Reproduction

With the base Lean library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/packform/check.py
~~~

The checker rebuilds the dependencies, audits 13 statements and replays 130 declarations across five modules.
