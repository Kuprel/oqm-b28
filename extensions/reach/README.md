# First determinant roots through 2,480 sites

[Lean proof](Reach047.lean) · [Exact checker](verify.py) · [Axiom audit](../../verification/lean438/Reach047.log) · [Exact verification](../../verification/lean438/Reach047Exact.log) · [Kernel replay](../../verification/lean438/Reach047Replay.log)

For $N=n+1$ sites, let $a_n$ be the first positive root of
$\det D_n(\varepsilon)$. For every $N\le2480$ we have

$$
a_n>0.1276605>0.12766>6/47.
$$

In particular, at $\alpha=50000/106383<0.47$ the signed ground
eigenvalue is negative throughout this finite range. The result
also applies to the following couplings. Every row asserts
$a_n>b$ for all sizes up to the stated cutoff.

| $b$ | $1/(2+b)$ | Sites |
| --- | --- | ---: |
| $255321/2000000$ | $2000000/4255321$ | 2,480 |
| $63833/500000$ | $500000/1063833$ | 2,479 |
| $12767/100000$ | $100000/212767$ | 2,478 |
| $16/125$ | $125/266$ | 2,431 |
| $602/4699$ | $4699/10000$ | 2,413 |
| $13/100$ | $100/213$ | 2,041 |
| $62/469$ | $469/1000$ | 1,571 |
| $1/7$ | $7/15$ | 445 |

## Proof

The preceding certificate reached 2,449 sites.
The [new certificate](H126Deep.json.gz) uses 256 levels and a
28-dimensional word space. The 1,027 matrix tests give the following
bound at $a=63/500$ for $N\ge8$. A shorter estimate also covers $N=7$.

$$
D_n(a)^2\succeq
\frac{2682516350636-1036484227(N-8)}{2^{44}}I.
$$

At a root $z$ a unit kernel vector $v$ satisfies
$\|D_n(a)v\|^2=N(z-a)^2$. The [six earlier estimates](../large/README.md)
exclude roots up to $249/2000$ through 2,480 sites when checked at the
new size. The displayed inequality excludes roots from $249/2000$ through
each $b$ in the table at its stated cutoff. The checker also tests the
next size for each row. Failure of this scalar inequality at the next
size only limits the reach of this estimate.

## Remaining condition for the limit

The theorem `strict_of_reach_tail` combines the sign at 2,480 sites
with the [fourth-order criterion](../step/Quartic.lean). A sufficient
condition for $p\le50000/106383<0.47$ is

$$
D_n(6383/50000)^2\succeq I/33000
\qquad\text{for every } n+1\ge2480.
$$

The overlap at 2,480 sites is intentional. Each step needs the
squared-charge bound at both sizes. This tail condition is open.

## Reproduce the checks

Build [large](../large/README.md#reproduce-the-checks) and
[step](../step/README.md#reproduce-the-checks) first. Run from B28.
The matrix checks are memory intensive. Run a single job if space is tight.

~~~sh
nice -n 19 python3 -B extensions/reach/verify.py
nice -n 19 lake env python3 -B extensions/reach/check.py --jobs 2 --resume
nice -n 19 lake env bash -ec '
  export LEAN_NAT_MAX_SIZE=268435456
  export LEAN_PATH=.lake/reach/out:.lake/large/out:.lake/step/out:.lake/band/out:.lake/credit/out:.lake/scale/out:.lake/wide/out:.lake/long/out:.lake/finite/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/reach/modules.txt
'
~~~
