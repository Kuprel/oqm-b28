# Counting resets on a ring

[Recurrence](PascalCounts.lean) · [Tail estimate](PascalTail.lean) · [Density argument](PascalLimit.lean) · [Integer test](PascalTest.lean) · [Kernel replay](records/replay.log)

If the thermodynamic energy density becomes positive after its first zero, an exponential increase must occur among the first $1+\lfloor 2k/23\rfloor$ normalized counts at **every sufficiently large ring size**, where $k=N^2$. The integer formulation and the reduction to log-concavity are proved in Lean. Proving that these increases cannot occur remains open.

## The counts

Start with any odd set of occupied sites on a ring of $N=n+3$ sites and choose a site $i$ at each step. All final sets are allowed.

* An ordinary step flips $i+1,i+2$ if $i$ is occupied and otherwise does nothing.
* A reset is allowed only when $i$ is empty. Choose between doing nothing and flipping $i+1,i+2$.

Write $g_{k,j}$ for the number of paths of length $k$ with exactly $j$ resets, and $d_{k,j}$ for the same count with singleton sets required at both ends. Put $M=2^{N-1}$. The [path identity](PascalBalance.lean) and [coefficient recurrence](PascalCounts.lean) give

$$
g_{k,0}=MN^k,\qquad g_{k,1}=kMN^k,
$$

$$
g_{k+1,j+2}+M d_{k,j}=N g_{k,j+2}+g_{k+1,j+1}.
$$

For $k>0$ set $w_{k,j}=\binom{k+j-1}{j}$ and $u_{k,j}=g_{k,j}/w_{k,j}$. The recurrence gives the [sharp cap](PascalCap.lean) $u_{k,j}\le MN^k$. The inequality is [strict](PascalStrict.lean) at every $j\ge2$. The counts are positive for $0\le j\le k$.

## A sufficient condition

For $k=N^2$, $m=\lfloor 2k/23\rfloor$, and $d$ a positive integer, the [test](PascalTest.lean) requires

$$
d^k w_{k,i} g_{k,j} \ \le\ (d+1)^k g_{k,i} w_{k,j}
\qquad(0\le i<j\le m).
$$

It suffices to pass the test along a sequence with both $d$ and $N$ tending to infinity. An even simpler sufficient condition is log-concavity of $(u_{k,j})_{j=0}^m$ at arbitrarily large sizes. Indeed $u_{k,0}=u_{k,1}$, so [log-concavity implies](PascalOrder.lean) the normalized counts are nonincreasing. The proof takes as inputs the least-zero property and $p>23/50$, both available from the [strict bracket](../neighborhood/OpenBracket43.lean).

## Why a short prefix suffices

For $\alpha\in(0,1/2)$ put $r=1-2\alpha$. The [normalized walk mass](../survival/README.md) is

$$
Z_\alpha=N^{-k}(1-r)^k\sum_{j=0}^k g_{k,j}r^j .
$$

The reset count uses the negative binomial weights $w_{k,j}(1-r)^k r^j$. For $23/50<\alpha<\beta<1/2$, suppose the ratios $u_{k,j}/u_{k,i}$ with $i<j\le m$ are bounded by $b^k$ for some $b\ge1$. The [paired sums](PascalCompare.lean) and [monotonicity of the truncated negative binomial mass](PascalWindow.lean) compare the two truncated path sums up to this same factor. When $j>m$ one has $23j>2k$. Since $0<r<2/25$, the [strict maximum](PascalTail.lean) of $(1-r)^{23}r^2$ at $2/25$ gives a number $0<z<1$ independent of $N$ such that

$$
(1-r)^k r^j\le z^k(1-2/25)^k(2/25)^j .
$$

Combining the estimates [yields](PascalMass.lean) $Z_\alpha\le b^k Z_\beta + z^k Z_{23/50}$.

Now set $\alpha=p$ and suppose $e(\beta)>0$. Choose $b>1$ with $b(1-e(\beta))<1$. The spectral radius $\rho_\beta=1-2E_N(\beta)/N$ is eventually at most $1-e(\beta)$, while $\rho_p^N\ge1/8$. Applying the [mass bounds](../survival/SurvivalBounds.lean) to the last display gives $1/32\le\max(z,b(1-e(\beta)))^N$ for every sufficiently large size that passes this comparison. The right side tends to zero. This proves the [obstruction](PascalTest.lean) since $(d+1)/d\le b$ for all sufficiently large $d$.

## Finite checks

The [script](ratios.py) reads the [marked counts](../pathgap/records/counts.txt), removes the optional marks on ordinary steps using the identity $C(s)=(1+s)^k G(s/(1+s))$, and checks the inverse transform. Here $G(r)=\sum_j g_{k,j}r^j$. At sizes 3 through 8 it also recomputes $G$ from the moves on every odd configuration.

The [integer results](records/ratios.log) for $3\le N\le21$ at $k=N^2$ give strict log-concavity at all 3,287 interior positions of the normalized reset rows. The same holds for the original marked counts divided by $\binom{2k}{j}$. For the ratios $R_j=u_{k,j}/u_{k,j-1}$, the exact checks give $1-R_{j+1}/R_j>3N/k^2$ for resets. The corresponding bound for marks is $9N/(10k^2)$. These finite checks are outside Lean.

## Verification

The [audit](PascalAudit.lean) covers 67 theorems. The [kernel replay](records/replay.log) checks 575 declarations in 38 modules. With the base library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/pascal/check.py
nice -n 10 python3 -B extensions/pascal/ratios.py | diff - extensions/pascal/records/ratios.log
~~~
