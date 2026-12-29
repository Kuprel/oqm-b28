# The cubic estimate through 2,227 sites

[Lean proof](Scale047.lean) · [Exact arithmetic](../../verification/lean438/Scale047Exact.log) · [Axiom audit](../../verification/lean438/Scale047.log) · [Kernel replay](../../verification/lean438/Scale047Replay.log)

For every chain of $N=n+1$ sites with $1\le N\le2227$ the
[signed charge](../../Kitaev/Cut/Cube.lean) satisfies

$$
D_n(b)^2\succeq\frac{b^3}{16}I,\qquad
\frac{6217}{50000}\le b\le\frac{6383}{50000}.
$$

This covers $6/47$ and $0.12766$. At the latter parameter,
$\alpha=1/(2+b)=50000/106383<0.47$. By
[`strict_of_scale_tail`](Scale047.lean), proving the same inequality at
this one parameter for **every $N\ge2228$** would give $p<0.47$.
The estimate here covers a finite range of lengths. It leaves the limit open.

## One certificate and a change of parameter

The [matrix data](H126Tri.json.gz) use an eight-bit window, a
28-dimensional space of words and 112 levels. There are 451 matrix tests,
three at the ends and in the bulk and four at each level. They use
the [telescoping proof](../wide/Flat.lean) and
[integer matrix checker](../wide/RawH.lean) of the preceding extension.
The dimension of the word space has increased from 13 to 28.

Put $a=63/500$, $h=2711113152660/2^{44}$ and $d=1157242711/2^{44}$.
For $N\ge8$ the new certificate gives
$D_n(a)^2\succeq(h-d(N-7))I$.
For $N=7$ we obtain this inequality from the
[estimate at $0.120$](../finite/Finite047.lean).
The [earlier short-chain proof](../wide/Wide047.lean) covers $N\le6$.

For a unit vector $v$ put $x=D_n(a)v$ and $y=D_n(b)v$.
The charge difference gives $\|x-y\|^2=N(a-b)^2$.
Expanding $\|x-8y\|^2\ge0$ gives

$$
8\|y\|^2\ge\|x\|^2-\frac87\|x-y\|^2.
$$

Thus a single rational comparison suffices for all the larger sizes
and all $b$ in the displayed interval. With $r=6383/50000$, $m=83/50000$,
it is

$$
h-d(2227-7)>r^3/2+\frac87\,2227\,m^2.
$$

The [independent check](verify.py) also verifies that this comparison
fails on replacing 2227 by 2228. It gives no counterexample to the
charge inequality at 2228 sites.

## Reproduce the checks

After [the previous extension](../wide/README.md#reproduce-the-checks),
run these commands at the repository root. One process may require
more than 20 GiB for the eight-bit window.

~~~sh
lake env python3 -B extensions/scale/check.py --jobs 2 --resume
python3 -B extensions/scale/verify.py
lake env bash -ec '
  export LEAN_NAT_MAX_SIZE=268435456
  export LEAN_PATH="$PWD/.lake/scale/out:$PWD/.lake/wide/out:$PWD/.lake/long/out:$PWD/.lake/finite/out:$PWD/.lake/lift/out:$PWD/.lake/depth/out:$PWD/.lake/count/out:$PWD/.lake/theorem1/out:$LEAN_PATH"
  while read -r module; do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/scale/modules.txt
'
~~~
