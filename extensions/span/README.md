# First determinant roots through 2,449 sites

[Lean proof](Span047.lean) · [Axiom audit](../../verification/lean438/Span047.log) · [Exact arithmetic](../../verification/lean438/Span047Exact.log) · [Kernel replay](../../verification/lean438/Span047Replay.log)

For $N=n+1$ sites, let $a_n$ be the first positive root of
$\det D_n(\varepsilon)$. For every $N\le2449$ we have

$$
a_n>0.127666>0.12766>6/47.
$$

In particular, at $\alpha=50000/106383<0.47$ the signed ground
eigenvalue is negative throughout this finite range. The result
also applies to the following couplings. Every row asserts
$a_n>b$ for all sizes up to the stated cutoff.

| $b$ | $1/(2+b)$ | Sites |
| --- | --- | ---: |
| $63833/500000$ | $500000/1063833$ | 2,449 |
| $12767/100000$ | $100000/212767$ | 2,448 |
| $16/125$ | $125/266$ | 2,401 |
| $602/4699$ | $4699/10000$ | 2,384 |
| $13/100$ | $100/213$ | 2,019 |
| $62/469$ | $469/1000$ | 1,557 |
| $1/7$ | $7/15$ | 443 |

## Proof

The [new certificate](H126Big.json.gz) uses 188 levels and a
28-dimensional word space. The 755 matrix tests give the following
bound at $a=63/500$ for $N\ge8$. A shorter estimate also covers $N=7$.

$$
D_n(a)^2\succeq
\frac{2670891107800-1045177833(N-8)}{2^{44}}I.
$$

At a root $z$ a unit kernel vector $v$ satisfies
$\|D_n(a)v\|^2=N(z-a)^2$. The [six earlier estimates](../large/README.md)
exclude roots up to $249/2000$ through 2,449 sites when checked at the
new size. The displayed inequality excludes roots from $249/2000$ through
each $b$ in the table at its stated cutoff. The checker also tests the
next size for each row. Failure of this scalar inequality at the next
size only limits the reach of this estimate.

## A separate sufficient condition for the limit

The theorem `strict_of_span_tail` combines the sign at 2,449 sites
with the [fourth-order criterion](../step/Quartic.lean). A sufficient
condition for $p\le50000/106383<0.47$ is

$$
D_n(6383/50000)^2\succeq I/33000
\qquad\text{for every } n+1\ge2449.
$$

The overlap at 2,449 sites is intentional. Each step needs the
squared-charge bound at both sizes. The [point proof](../certified/README.md) establishes a smaller upper bound on $p$ independently of this condition.

## Reproduce the checks

Build [large](../large/README.md#reproduce-the-checks) and
[step](../step/README.md#reproduce-the-checks) first. Run from B28.
The largest individual matrix check used 23.2 GiB.

~~~sh
nice -n 10 python3 -B extensions/span/verify.py
nice -n 10 lake env python3 -B extensions/span/check.py --jobs 1 --resume
nice -n 10 lake env bash -ec '
  export LEAN_NAT_MAX_SIZE=268435456
  export LEAN_PATH=.lake/span/out:.lake/large/out:.lake/step/out:.lake/band/out:.lake/credit/out:.lake/scale/out:.lake/wide/out:.lake/long/out:.lake/finite/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/span/modules.txt
'
~~~
