# The exact endpoint through 2,299 sites in Lean

[Proof](WindowSites.lean) · [Axiom audit](../../verification/lean438/WindowSites.log) · [Kernel replay](../../verification/lean438/WindowSitesReplay.log) · [Independent scalar check](verify.py)

For $\alpha=100000/212943$ the cut has a strictly negative signed ground
eigenvalue and a nonzero determinant at every size through 2,299 sites.
The first positive determinant root in $\varepsilon=1/\alpha-2$ is strictly
above $0.12943235$ at these sizes. In particular the interval through
$0.12943$ is free of positive roots.

At 503 sites the following stronger quantitative inequality holds for
every real vector $v$ and every $0.126\le\varepsilon\le0.12943$.

$$
\|D_{502}(\varepsilon)v\|^2\ge0.07632377\,\|v\|^2.
$$

The same bound holds for all sizes from 7 through 503. Replacing the
coefficient with $1.27248\times10^{-8}$ extends it through 2,299 sites.
Here $D_n$ has $n$ free bits, so the site count is $N=n+1$.

## Proof

We use the [nine-site estimate](../nine/README.md) at $a=63/500$. It gives
a lower bound $c_N=(2669042268556-956616302(N-7))/2^{44}$ for the square
of the charge. The [difference identity](../interval/RootDistance.lean)
gives $\|(D_n(a)-D_n(b))v\|^2=N(a-b)^2\|v\|^2$. Expanding the squared norm
of $((1+t)D_n(b)-D_n(a))v$ gives the bound

$$
\|D_n(b)v\|^2\ge
\frac{t c_N-(t+1)N(a-b)^2}{t+t^2}\|v\|^2.
$$

Use $t=0.27845$ through 503 sites and $t=1458$ through 2,299 sites.
The first-root bounds use strict decrease of the first root with size.
The [separate result at 503 sites](../cut144/README.md) extends the sign
statement further in the coupling.

**Scope.** These finite results are unconditional Lean theorems. They
give no conclusion about the infinite-volume density on their own.
The [all-size argument](../certified/README.md) separately proves zero limiting density at this coupling in Lean.

## Reproduction

Build [the nine-site proof](../nine/README.md#reproduce-the-checks) first.
From the B28 root run

~~~sh
nice -n 10 python3 -B extensions/windowsites/verify.py
nice -n 10 lake env bash extensions/windowsites/check.sh
~~~
