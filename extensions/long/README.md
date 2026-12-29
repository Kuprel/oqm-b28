# The charge square from 503 through 537 sites

[Lean proof](Long047.lean) · [Exact checks](../../verification/lean438/Long047Exact.log) · [Axiom audit](../../verification/lean438/Long047.log) · [Kernel replay](../../verification/lean438/Long047Replay.log) · [Next estimate](../wide/README.md)

The [earlier finite proof](../finite/README.md) leaves a hypothesis from
503 sites onward. Here we prove the next 35 cases over an interval of
couplings. Write $N=n+1$ for the number of sites, $b=1/\alpha-2$ and
$D_n(b)$ for the [signed charge](../../Kitaev/Cut/Cube.lean).

The [128-level certificate](W120K128.json.gz) keeps the seven-bit window
of W120. It replaces the 64 levels of that certificate with 128 and
gives a smaller loss per site. In units of $2^{-44}$ put
$h=3247167539002/2^{44}$ and $d=4935499839/2^{44}$. At $a=3/25$ the
bound is

$$
D_n(a)^2\succeq(h-d(N-7))I\qquad(N\ge7).
$$

For $A=D_n(a)$ and $B=D_n(b)$ the identity
$(A-B)^2=N(a-b)^2 I$ and positivity of $(A-16B)^2$ imply

$$
B^2\succeq A^2/16-(A-B)^2/15
\succeq\left(\frac{h-d(N-7)}{16}-\frac{N(a-b)^2}{15}\right)I.
$$

The last expression at $N=537$ and $b=6383/50000$ is larger than
$b^3/16$. Monotonicity on $a\le b\le6383/50000$, together with the
[short-chain estimate](../finite/Finite047.lean), gives the cubic
bound on this interval for every $N\le537$. In particular it holds at
$6/47$ and at the slightly larger value $6383/50000$ corresponding to
$\alpha=50000/106383<0.47$.

At a determinant root $t$, testing on a kernel vector instead gives
$h+7d\le N(d+(t-a)^2)$. The earlier proof covers $0<t\le0.122$
through 615 sites. The last inequality excludes roots from $a$
through $0.12769$ for $7\le N\le549$. Monotonicity of the first
root includes the remaining smaller sizes.

The theorem `strict_of_long_tail` assumes the cubic estimate from
538 sites onward at the single parameter $6383/50000$.
[Increasing the window to eight bits](../wide/README.md) proves
another 218 sizes.

## Reproduce the checks

Run the independent Python check in the B28 root with Python 3.10 or later.
It rebuilds the matrices from the certificate and checks all 1,160 tests.

~~~sh
python3 -B extensions/long/verify.py
~~~

After the [finite proof](../finite/README.md#reproduce-the-checks),
use Lean 4.38.0-rc2 to build and replay this extension.

~~~sh
export LEAN_NUM_THREADS=1
lake env python3 -B extensions/long/check.py --jobs 3 --resume
lake env bash -ec '
  export LEAN_PATH="$PWD/.lake/long/out:$PWD/.lake/finite/out:$PWD/.lake/lift/out:$PWD/.lake/depth/out:$PWD/.lake/count/out:$PWD/.lake/theorem1/out:$LEAN_PATH"
  while read -r module; do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/long/modules.txt
'
~~~
