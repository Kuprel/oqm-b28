# A zero at 500/1039

[Proof note](credit.pdf) · [Typst source](credit.typ) · [Combined theorem](CreditBracket.lean) · [Lean audit](../../verification/lean438/CreditBracket.log) · [Independent checks](../../verification/lean438/CreditBracketExact.log) · [Kernel replay](../../verification/lean438/CreditBracketReplay.log)

For the periodic supersymmetric Kitaev chain let $p$ denote the first
zero of the limiting energy density on $[0,1/2]$. This extension proves

$$
D_n(39/500)^2\succeq\tfrac1{200}I\quad(n\ge0),\qquad
e(500/1039)=0,\qquad 0.4601+2\cdot10^{-28}<p\le\frac{500}{1039}<0.481232 .
$$

Here $D_n$ is the [signed charge](../../Kitaev/Cut/Cube.lean) on $n$ free
bits. The implication for the density uses the [cubic criterion](../../Kitaev/Cut/Cubic.lean).
This endpoint alone improves the upper bound on $p$ by $173500/107591567$
over the [previous interval](../lift/README.md). A separate
[interpolation proof](../band/README.md) covers the interval up to $1/2$.
The estimates leave the number of transitions open.

## Two terms saved by cutting at an empty run

Set $g=1+\varepsilon$. Number the bits from zero and let $x_j$ be the
indicator of occupation, with $x_j=0$ before the chain. On states supported
on a run of 12 zeros starting at $i\ge1$, [the splitting lemma](CreditCut.lean)
gives the squared charge of the remaining chain plus the diagonal term

$$
13\varepsilon^2+F_i(x),\qquad
F_i(x)=4g x_{i-1}+4\varepsilon x_{i-2}.
$$

The 12 bonds in the run supply $12\varepsilon^2+4g x_{i-1}$. All flips
meeting the run have zero quadratic form there. On the left the
partial charge square with terminal parameter 1 leaves
$\varepsilon^2+4\varepsilon x_{i-2}$. Both contributions are nonnegative.

There are 800 possible starts in a block. Write $a_i$ for a run indicator
and $k=\sum_i a_i$. The [second noise certificate](CreditNoise.lean)
bounds the same flip cost as the ordinary one, with the addition of
$\sum_i a_i F_i$ to a smaller affine allowance. To keep the matrices
entrywise comparable we add $5-F_i$ on the diagonal at each hit and
increase the coefficient of $k$ by 5. The [eight diagonal checks](CreditTouch.lean)
recover the exact correction for all assignments to the two preceding
bits and the spectator bit.

## Paying for a flip

The new [weight vector](CreditWeights.lean) is
$w(a)=(r_k,\sqrt C g_k,\sqrt C t_k,u_k a)$ with unit norm and
$C=419068087026104/2^{44}$. For an indicator vector $b$ after a flip
put $l=\sum_i b_i$ and $\Delta=\sum_i |a_i-b_i|$. Then
$|k-l|\le\Delta\le13$. The [row tests](CreditRows.lean) imply

$$
\|w(a)-w(b)\|^2\le(g_k g_l+t_k t_l)\Delta,\qquad 0\le g_k\le u_k.
$$

In the [splitting identity](CreditSplit.lean), the two scalar coordinates
cancel the two energy charges in the noise bounds. The extra cost
$g_k^2\sum_i a_i F_i$ is paid by $u_k^2\sum_i a_i F_i$. With $y$ the
content of the next block and $L_1,L_0$ the corrected and ordinary
affine costs, the remaining lower bound is

$$
k u_k^2\left[E(1-y)-w_2-d\left(800-\frac{k+1}{2}\right)\right]
-g_k^2 L_1(k)-t_k^2 L_0(k).
$$

The position term follows by summing the $k$ smallest possible positions.
The boundary estimates, 801 counts and 200 right cells give the first
table. After 20 doublings the constant in the final quadratic bound is
$740/131072$. The larger scales cost at most $1/2048$, leaving
$169/32768>1/200$. Separate checks cover the short chains.

## Reproduce the checks

Run these commands from the B28 directory after the
[lift checks](../lift/README.md). The first two commands use Python
integer and rational arithmetic, independently of Lean.

```sh
python3 -B extensions/credit/verify.py --jobs 2
python3 -B extensions/credit/rebuild.py
lake env python3 -B extensions/credit/check.py --jobs 4 --resume
```

The build checks 996 matrix inequalities, the table conditions and the
implications for $p$. To replay the new declarations with the Lean kernel,
use the same build directories as for the checks.

```sh
lake env bash -ec '
export LEAN_PATH=.lake/credit/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
while read -r module
do
    lean --run checks/Replay.lean --module "$module"
done < .lake/credit/modules.txt'
```
