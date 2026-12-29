# Zero density on $[250/523,1/2]$

[Lean theorem](FieldBracket.lean) · [Axiom audit](../../verification/lean438/FieldBracket.log) · [Independent exact check](../../verification/lean438/FieldBracketExact.log) · [Kernel replay](../../verification/lean438/FieldBracketReplay.log)

For every number $n$ of free bits,

$$
D_n(\varepsilon)^2\succeq\frac1{7000}I
\qquad\left(\frac9{100}\le\varepsilon\le\frac{23}{250}\right).
$$

The [preceding interval](../peak/README.md) gives a lower bound $9/100$ on the limit of the first positive determinant roots. Every finite first root lies strictly above this limit. The new estimate excludes roots through $23/250$. The [limiting-root theorem](../../Kitaev/Cut/Roots.lean) now gives zero density from $1/(2+23/250)=250/523$ through $1/2$. For the first zero $p$ this proves

$$
0.4601+2\cdot10^{-28}<p\le\frac{250}{523}<0.478012.
$$

## Charging a flip near the boundary

A cut at 12 empty bits leaves a positive term depending on the two preceding bits. The [cut weights](../credit/README.md) use this term to reduce the cost of a flip. To bound the remaining cost we can choose how to complete the squares at the two ends of a window.

The [left correction](FieldLeftWin.lean) uses a real matrix $A$ on five bits. Flipping its first bit on both indices must transpose the matrix. With $X$ the first-bit flip, the requirement is $XAX=A^T$. The [square identity](FieldSquare.lean) then pairs the two adjoint terms across the boundary. If $Z$ is the diagonal sign on the preceding bit, the resulting quadratic form has matrix

$$
Z\otimes(A+A^T)-I\otimes A^T A.
$$

The [right correction](FieldRightWin.lean) uses a skew-symmetric matrix $B$ on five bits. Its linear term uses the commutator of the last-bit sign with $B$, multiplied by the flip of the adjacent bit. The quadratic cost is $B^T B$ on the five bits. Both corrections therefore fit into six-bit windows. The [integer layout checks](FieldLayout.lean) verify the transposition and skew conditions and identify the entries of the resulting matrices.

For either matrix $M$ the quadratic cost interpolates by

$$
(1-t)M_0^TM_0+tM_1^TM_1-M_t^TM_t
=t(1-t)(M_1-M_0)^T(M_1-M_0),\quad M_t=(1-t)M_0+tM_1.
$$

The right side is positive semidefinite for $0\le t\le1$. Thus the two [endpoint](B090.json.gz) [certificates](B092.json.gz) control the corrected cost on the whole interval. The [interpolation proof](FieldInterpolate.lean) also accounts for the dependence on $\varepsilon$ in the charge.

## Exact checks

The [parameters](settings.py) give the energy bounds

$$
(E,d,w_1,w_2)=\left(\frac{51}{125},\frac{421789}{10^{10}},
\frac{1838251}{12500000},\frac{37469}{10^8}\right).
$$

The independent calculation checks $2(584+3\cdot206)=2404$ matrices, the four interpolations, 801 norms, 10,322 pairs of counts and 160,200 initial inequalities. The initial table and 20 doublings contain 1,640,000 entries. The last table gives $956/131072$. The loss at all subsequent scales is at most $1/2048$, leaving $223/32768>1/7000$. Separate matrix estimates cover short chains.

## Reproduce the checks

Complete the [previous checks](../peak/README.md#reproduce-the-checks) first. Run from the B28 directory.

~~~sh
nice -n 19 python3 -B extensions/field/verify.py --jobs 1
nice -n 19 python3 -B extensions/field/rebuild.py
nice -n 19 lake env python3 -B extensions/field/check.py --jobs 2 --resume
nice -n 19 lake env bash -ec '
  export LEAN_PATH=.lake/field/out:.lake/peak/out:.lake/arc/out:.lake/front/out:.lake/band/out:.lake/credit/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  export LEAN_NAT_MAX_SIZE=268435456
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/field/modules.txt
'
~~~
