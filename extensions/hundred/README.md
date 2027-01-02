# Zero density from $10/21$ through $1/2$

[Theorem](HundredBracket.lean) · [Exact checker](verify.py) · [Regeneration](rebuild.py) · [Axiom audit](../../verification/lean438/HundredBracket.log) · [Arithmetic](../../verification/lean438/HundredBracketExact.log) · [Kernel replay](../../verification/lean438/HundredBracketReplay.log)

For every number $n$ of free bits the cut charge satisfies
$$
D_n(\varepsilon)^2\succeq I/4200 \qquad (49/500\le\varepsilon\le1/10).
$$
Every first positive determinant root is strictly greater than $49/500$ by the [preceding estimate](../interval98/README.md). The new inequality excludes roots from there through $1/10$. Thus the limiting first root is at least $1/10$. The [root criterion](../../Kitaev/Cut/Roots.lean) gives
$$
p\le \frac1{2+1/10}=\frac{10}{21}=0.47619047619\ldots
$$
and zero energy density at every coupling between $10/21$ and $1/2$. The [lower bound](../rise/README.md) is $p>0.460135$. The [separate point proof](../certified/README.md) gives a smaller upper bound on $p$.

## Keeping the dependence on the counts

The [two-bit correction and boundary estimate](../twin/README.md) use runs of twelve empty bits. The two adjacent blocks have 800 possible starts each. Write $i,k$ for their counts. At $t=0$ the parameter is $1/10$ and at $t=1$ it is $49/500$. The [endpoint certificates](HundredNodes.lean) use 584 energy inequalities and three sets of 206 inequalities for the changes caused by a flip at each end of this interval.

The [profiles](HundredProfile.lean) keep the two sets of coefficients separate. For each $i,k$, the first estimate has the form
$$
(1-t)P_i(k)+tQ_i(k)-t(1-t)B_i.
$$
The functions $P_i,Q_i$ are affine in $k$. The cost $B_i$ is independent of $k$. This allows the [row proof](HundredRows.lean) to check the quadratic in $t$ at just nine values of $k$, from 0 to 800 in steps of 100. Interpolation in $k$ gives a lower bound everywhere between consecutive knots. The table uses the largest actual count in each cell, $2j+1$ for $0\le j<399$ and $800$ for $j=399$. The independent checker bypasses the knots by testing the quadratic directly at those 400 counts for each $i$.

## Doubling the block length

The [table proof](assembly.py) uses 400 cells on each axis. At each of twenty doublings, the [local variation estimate](../localized/README.md) controls the change in the cut weights. The [specialization](grid.py) retains the proved inequalities on the finer grid and uses units of $2^{-60}$ for the intermediate cost calculation. The kernel checks eight groups of fifty rows per doubling. Twenty intermediate tables and twenty-one main tables contain 6,560,000 entries in all.

After allowing for every later doubling the [long-chain bound](HundredFinal.lean) is
$$
\frac{86}{131072}-\frac1{2400}=\frac{1177}{4915200}>\frac1{4200}.
$$
The final proof combines this estimate with the short-chain estimates. It applies at 503 sites ($n=502$) and every larger size. The proof of zero density in this directory uses no external numerical assumptions.

## Reproduce the checks

Complete the [previous checks](../interval98/README.md#reproduce-the-checks) first. Run the following commands from the B28 directory.

~~~sh
nice -n 10 python3 -B extensions/hundred/verify.py --jobs 1
nice -n 10 python3 -B extensions/hundred/rebuild.py
nice -n 10 lake env python3 -B extensions/hundred/check.py --jobs 2 --resume
nice -n 10 lake env bash -ec '
  export LEAN_PATH=.lake/hundred/out:.lake/interval98/out:.lake/twin/out:.lake/localized/out:.lake/field/out:.lake/peak/out:.lake/arc/out:.lake/front/out:.lake/band/out:.lake/credit/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  export LEAN_NAT_MAX_SIZE=268435456
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/hundred/modules.txt
'
~~~

The kernel replay verified all 5,585 declarations in 327 modules. All 23 audited statements use only the standard axioms of propositional extensionality, choice and quotient soundness.
