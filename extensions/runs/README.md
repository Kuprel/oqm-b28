# Consecutive increases are necessary for a return of positive density

[Main result](MarkRunMany.lean) · [Variance](MarkRunMoments.lean) · [Order](MarkRunOrder.lean) · [Local comparison](MarkRunBlock.lean) · [Energy](MarkRunEnergy.lean) · [Replay](records/replay.log)

Let $e$ be the thermodynamic ground energy density. Take $11/24\le\alpha\le\beta<1/2$, $e(\alpha)=0$ and $e(\beta)>0$. Put $k=N^2$. Write $c_j$ for the number of [odd paths](../survival/README.md) of length $k$ with $j$ marks in total. Define

$$
 R_j=\frac{c_j}{\binom{2k}j},
 \qquad J_z=\lfloor(2k+1)(1-2z)\rfloor .
$$

For **every** $N\ge3$ with $Ne(\beta)\ge25$, [Lean proves](MarkRunMany.lean) there is an integer $J_\beta\le j<J_\alpha$ such that

$$
 (2k-l)c_l < (l+1)c_{l+1}
 \quad\text{for every integer}\quad
 j\le l\le j+\frac{(1-2\beta)\min(1,e(\beta))}3\,k .
$$

In particular the normalized counts $R_l$ must increase on an uninterrupted block of length proportional to $k$. To prove a single transition it suffices that the longest such run starting at any index up to $k/5$ be $o(k)$ on some unbounded sequence of sizes. Arbitrarily many isolated increases are allowed. This is an open condition. The [integer checks](../survival/records/counts.log) through 22 sites have no increases at all. The [two-direction bound](../boxrise/README.md) applies to a different table where the two mark counts are prescribed separately.

## From one large increase to a whole block

At an occupied site the marked move copies the ordinary move. At an empty site one of the two marked stays copies the ordinary stay. Call all other marked moves extra. Let $a_i$ count paths with $i$ extra marks and no copies. For fixed total $j$, group paths by $i$, assigning weight

$$
 w_{ji}=a_i\binom{k-i}{j-i}
$$

for $i\le j$, and zero otherwise. Their sum is $c_j$ by the [copy expansion](../central/CentralCopies.lean). Under this distribution let $M_j$ be the mean number of copies. Counting one or two distinguished copies gives

$$
 M_j=(k-j+1)c_{j-1}/c_j,\qquad
 \mathbb E[(j-i)^2]=M_j(1+M_{j-1})
$$

for $2\le j\le k$. Thus $M_j\le1+M_{j-1}$ by nonnegative variance, so the mean number of extra moves $j-M_j$ is nondecreasing.

For $0\le j<k$, $R_{j+1}>R_j$ exactly when the mean number of extra moves with $j+1$ marks exceeds $k(j+1)/(2k-j)$. The [threshold](MarkRunBarrier.lean) grows by at most one per step up to $k/3$. A large enough excess therefore persists. More precisely, put $x=1-2\beta$ and $d=\min(1,e(\beta))$. For $2kx\le j+1$ and $5j\le k$, the inequality $R_{j+1}>\exp(d)R_j$ forces this excess to be greater than $xdk/3$.

## Where the first increase comes from

The [prescribed coefficient test](../central/README.md) at $\alpha$ gives $N^k\le2^{32N}R_{J_\alpha}$. If every ratio from $J_\beta$ to $J_\alpha$ were at most $\exp(d)$, the [mass transfer](MarkRunMass.lean) and [energy estimate](MarkRunEnergy.lean) would give

$$
 2N^2 e(\beta)<25N+N^2 d.
$$

This contradicts $Ne(\beta)\ge25$. [The forced increase](MarkRunForce.lean) is therefore in the required range. No assumption about uniqueness of the transition enters these bounds.

## Reproduction

With the base library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/runs/check.py
~~~

The checker rebuilds the dependencies, [audits](MarkRunAudit.lean) the 28 statements and replays all 75 declarations in the nine new modules.
