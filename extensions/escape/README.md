# Return to a singleton after any number of steps

[The front](EscapeSite.lean) · [How it moves](EscapeEdge.lean) · [Local inequality](EscapeRun.lean) · [Sum over sites](EscapeDrop.lean) · [All cuts](EscapeWeight.lean) · [Iteration](EscapeTarget.lean) · [Visits](EscapeReturn.lean) · [Square window](EscapeWindow.lean) · [Replay](records/replay.log)

Start at any configuration with an odd number of particles on $N=n+3$ sites. At each ordinary step choose a uniform site $j$. If occupied, toggle the sites $j+1,j+2$. Otherwise stay put. Write $A$ for this stochastic matrix and $q$ for the indicator of the singletons.

For every $k\ge0$ and every start $u$, Lean proves [unmarked](EscapeTarget.lean)

$$
 (A^k q)(u)\le10\left(1-\frac1{20N}\right)^k+40N^2(9/10)^{N-3}.
$$

The second term allows the walk to travel around the ring. In particular the estimate applies on the $N^2$ time scale of the [two-variable test](../duo/README.md).

## Expected visits

Let $v_k=\sum_{i=0}^{k-1} A^i q$. Its value at $u$ counts expected visits to the set of singletons before time $k$. The [squared norm](EscapeReturn.lean) uses the unweighted sum over all odd initial states. For $N\ge259$ and $0\le k\le N^2$, [square_bound](EscapeWindow.lean) gives

$$
 \sum_u v_k(u)^2 \le 4001N^3.
$$

Each ordinary update is an involution. Thus $A$ is symmetric, so the sum is $\sum_{i,j<k} q^\top A^{i+j}q$. The geometric part of the bound sums to at most $10N(20N)^2$. The remaining part is at most $N^3$ since $40N^4(9/10)^{N-3}\le1$ for these sizes.

## Proof of escape

Cut the ring just before a site $b$ and number the sites starting at $0$. Write $L$ for the greatest occupied index and $f_b=(9/10)^L$. An occupied site exists because parity is odd. Away from the cut, $L\le N-3$, the following table gives upper bounds on the change in $f_b$, as fractions of its old value.

| Update site | Predecessor of $L$ empty | Predecessor of $L$ occupied |
| --- | ---: | ---: |
| $L$ | $-19/100$ | $-19/100$ |
| $L-1$ | $0$ | $-1/10$ |
| $L-2$ | $7/50$ | $7/50+1/10$ |
| Any other | $0$ | $0$ |

Indeed, an update at $L$ advances two sites, and one at an occupied predecessor advances one site. An update two sites back can move the front back by at most two sites. If the predecessor was empty the update leaves it occupied whenever it moves the front back at all. The two increases in the table round up $10/9-1$ and $(10/9)^2-1$. The sum in either column is $-1/20$.

At the last two sites the front can still move back by at most two, so the new weight is at most $2(9/10)^{N-3}$. Summing over all cuts gives a weight $w=\sum_b f_b$ with

$$
 q\le w\le10,\qquad
 Aw\le\left(1-\frac1{20N}\right)w+2N(9/10)^{N-3}.
$$

The first inequality uses the cut at the lone occupied site. For the upper bound, fix any occupied site and sum the geometric weights of its positions over all cuts. Iteration proves the claim.

The argument handles the ordinary part of a walk. The full single-transition question also involves paths carrying both directions of marks and remains open.

## Verification

The [audit](EscapeAudit.lean) checks 40 statements and the [kernel replay](records/replay.log) checks 104 declarations in eight new modules. From the project root with the base Lean library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/escape/check.py
~~~
