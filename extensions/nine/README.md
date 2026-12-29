# First determinant roots through 2,662 sites

[Lean proof](Nine047.lean) · [Axiom audit](../../verification/lean438/Nine047.log) · [Exact verification](../../verification/lean438/Nine047Exact.log) · [Kernel replay](../../verification/lean438/Nine047Replay.log) · [Exact checker](verify.py) · [Certificate](H126Wide.json.gz)

Let $a_n$ be the first positive root of $\det D_n(\varepsilon)$ for $N=n+1$ sites.
For every $N\le2662$, including 503 sites,

$$
a_n>0.1276605>0.12766>6/47.
$$

The signed ground eigenvalue is therefore negative at both
$\alpha=50000/106383$ and $\alpha=0.47$ throughout this size range.
Every row below gives a strict lower bound $a_n>b$ for every size up
to and including its stated cutoff.

| $b$ | $1/(2+b)$ | Sites |
| --- | --- | ---: |
| $255321/2000000$ | $2000000/4255321$ | 2,662 |
| $63833/500000$ | $500000/1063833$ | 2,661 |
| $12767/100000$ | $100000/212767$ | 2,660 |
| $16/125$ | $125/266$ | 2,605 |
| $602/4699$ | $4699/10000$ | 2,584 |
| $13/100$ | $100/213$ | 2,161 |
| $62/469$ | $469/1000$ | 1,639 |
| $1/7$ | $7/15$ | 449 |

## Proof

The [previous estimate](../reach/README.md) reached 2,480 sites.
The new estimate uses a nine-site block, 192 levels and a 28-dimensional
word space. Its 771 matrix tests give, at $a=63/500$ and for $N\ge9$,

$$
D_n(a)^2\succeq
\frac{2667129035952-956616302(N-9)}{2^{44}}I.
$$

The [shorter certificate](../scale/README.md) gives this inequality for
$N=7,8$. At a determinant root $z$, a unit kernel vector $v$ satisfies
$\|D_n(a)v\|^2=N(z-a)^2$. At 2,662 sites, the [first six estimates](../large/README.md)
exclude roots between $39/500$ and $12437/100000$. The bound on the
limiting root already excludes all smaller positive values. The
displayed estimate excludes roots from $12437/100000$ through each
$b$ at the indicated size. Strict decrease of $a_n$ extends each row to
all smaller sizes. The checker also verifies that the last scalar
estimate runs out at the next size. The true cutoff could be higher.

## A sufficient condition for the thermodynamic limit

The theorem `strict_of_nine_tail` uses the [fourth-order criterion](../step/Quartic.lean).
It would imply $p\le50000/106383<0.47$ given the additional inequality

$$
D_n(6383/50000)^2\succeq I/33000
\qquad\text{for every } n+1\ge2662.
$$

This condition remains open. Each step uses consecutive sizes, so the
first required size is 2,662 itself. The finite-size result alone gives
no bound on $p$.

## Reproduce the checks

Build [large](../large/README.md#reproduce-the-checks) and
[step](../step/README.md#reproduce-the-checks) first. Run from B28.
The largest Lean module used 135.3 GiB. Both the build script and the replay command increase the maximum numeral size for this proof. Use a single worker for these modules.

~~~sh
nice -n 19 python3 -B extensions/nine/verify.py
nice -n 19 lake env python3 -B extensions/nine/check.py --jobs 1 --resume
nice -n 19 lake env bash -ec '
  export LEAN_NAT_MAX_SIZE=1073741824
  export LEAN_PATH=.lake/nine/out:.lake/large/out:.lake/step/out:.lake/band/out:.lake/credit/out:.lake/scale/out:.lake/wide/out:.lake/long/out:.lake/finite/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/nine/modules.txt
'
~~~
