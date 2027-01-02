# Uniform bounds for rings after the first zero

[Ranges](AfterZeroRanges.lean) · [Combining the ranges](AfterZeroRings.lean) · [Main theorem](AfterZeroTotal.lean) · [Replay](records/replay.log)

Let $p$ be **any** zero of the limiting energy density on $[0,1/2]$. For example, take the [first zero](../synthesis/README.md). At every coupling $p\le x\le X$ and for **every** length $N\ge 503$, the periodic ground energy per site $E_N(x)/N$ is strictly below the corresponding bound.

| $X$ | Upper bound |
|---|---|
| $100000/212943$ | $0.00030317627034$ |
| $0.47$ | $0.00030422592225$ |
| $8000/16801$ | $0.00032079877474$ |
| $1/2$ | $0.00038531567197$ |

At the two points $p$ and $100000/212943$ with $p$ the first zero, the [point estimates](../interference/README.md) give the smaller $0.000303118018$. The present argument also covers every intermediate coupling, including points where the density could still be positive. It gives strict positivity on each finite ring when $x<1/2$.

## Calculation

The [height bounds](../crown/README.md) and the [interval of zeros](../balance/README.md) supply $e(x)\le s$ in each row. The [finite-ring estimate](../bulkedge/README.md) then gives $E_N(x)<(N-2)s+H$ for every $N\ge4$. All decimal constants are rational numbers in Lean.

| Range of $x$ | $s$ | $H$ |
|---|---|---|
| $[p,0.464]$ | $0.0000013129711$ | $0.14620917460$ |
| $[0.464,0.467]$ | $0.0000000019652$ | $0.14899587790$ |
| $[0.467,100000/212943]$ | $0.0000000006783$ | $0.15249732415$ |
| $[0.467,0.47]$ | $0.0000000006783$ | $0.15302529906$ |
| $[0.47,8000/16801]$ | $0.0000000004322$ | $0.16136156716$ |
| $[8000/16801,1/2]$ | $0$ | $0.19381378300$ |

For each row a bound $v\ge s$ with $503v\ge501s+H$ also satisfies $Nv\ge(N-2)s+H$ whenever $N\ge503$. The two rows starting at $0.467$ use different trial parameters for different endpoints.

## What a return would require

Suppose $p<x\le1/2$ and $e(x)>0$. The [obstruction theorem](AfterZeroTotal.lean) puts $x<8000/16801$. For each $r>0$ and $K\ge0$ there is a nonempty open interval between $p$ and $x$ on which

$$
0<e(y)<r,\qquad
g(y)<-K e(y)\log(1/e(y)),\qquad
0<E_N(y)/N<0.00032079877474\quad(N\ge503).
$$

Here $g$ is the [two-site field](../bulkstate/README.md). The interval is common to all the lengths. Whether such a return occurs remains open.

## Verification

Build the base library, [crown](../crown/README.md) and [balance](../balance/README.md) including their prerequisites. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/afterzero/check.py
~~~

The checker uses the generated libraries under `.lake` by default. Set `B28_DEPS` to the directory containing those dependencies if needed. It recompiles the boundary and state estimates, audits 15 statements and replays 22 declarations across the three new modules.
