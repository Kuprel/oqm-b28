# A path count for the zero set of the periodic chain

[Zero test](SurvivalThreshold.lean) · [One sign change](SurvivalCrossing.lean) · [Adjacent counts](SurvivalOrder.lean) · [Integer program](tally.cpp) · [Records](records/replay.log)

For the physical periodic Kitaev chain, one explicit polynomial inequality per size detects zero limiting energy. The following statement would prove a single transition in [B28](https://openquantumproblems.com/p/B28).

> For arbitrarily large $N$, the polynomial $Q_N$ below has at most one change of coefficient sign, reading from low degree to high.

The [exact calculations](records/counts.log) cover $3\le N\le 19$. The assertion for unbounded $N$ remains open. The Lean proof establishes the reduction and the zero test for every size. It uses no numerical results from the calculations.

## The walk

A state is a configuration of odd occupation on a ring of $N\ge3$ sites. Choose any initial state. At each step choose a site $i$. A flip toggles both $i+1$ and $i+2$ modulo $N$.

| Occupation at $i$ | Ordinary choices | Marked choices |
| --- | --- | --- |
| Occupied | Flip | Flip |
| Empty | Stay | Flip, or stay in either of two distinguishable ways |

Let $c_{k,j}$ count the length-$k$ paths with $j$ marked steps, summed over every initial and final state. Set $P_k(s)=\sum_j c_{k,j}s^j$. These counts depend on $N$. For $k=N^2$ define

$$
Q_N(s)=8^N P_k(s)-N^k(1+s)^{2k}.
$$

For $0<\alpha<1/2$ put $s=(1-2\alpha)/(2\alpha)$. Then

$$
e(\alpha)=0\quad\Longleftrightarrow\quad Q_N(s)\ge0\text{ for every }N\ge3
\quad\Longleftrightarrow\quad Q_N(s)\ge0\text{ for arbitrarily large }N.
$$

[SurvivalCount](SurvivalCount.lean) defines $P_k$ over the natural numbers. In Lean, the size index is $n=N-3$, and bit zero is occupied. The integer program uses a set bit for an occupation.

## Why the test works

Let $K(s)$ be the [matrix of one step](SurvivalWalk.lean), with weight 1 per ordinary choice and weight $s$ per marked choice. It is symmetric because the occupation at the chosen site is unchanged. The [periodic row formula](../../Kitaev/PeriodicRows.lean) gives a [strictly positive eigenvector](SurvivalState.lean) with eigenvalue $N(1+s)^2\rho$, where

$$
\rho=1-2E_N(\alpha)/N,\qquad 0\le\rho\le1 .
$$

Here $E_N$ is the total energy. The [sum of all entries](SurvivalMass.lean) of $K(s)^k$ lies between this eigenvalue to the power $k$ and that quantity times the number of configurations. In particular

$$
\rho^k\le Z_k(\alpha):=\frac{P_k(s)}{N^k(1+s)^{2k}}\le 2^N\rho^k.
$$

For zero density, the [finite-size estimate](../../Kitaev/SpinEstimate.lean) gives $E_N\le\sqrt2\,\alpha<3/4$. The elementary bound $(1-3/(2N))^N\ge1/8$ gives $Z_{N^2}\ge 8^{-N}$. Conversely, if this test passes, $\rho^N\ge1/16$, so Bernoulli's inequality gives $E_N\le15/2$. A fixed bound on total energy along any unbounded sequence of sizes implies zero density. [SurvivalWindow](SurvivalWindow.lean) and [SurvivalThreshold](SurvivalThreshold.lean) prove both implications.

## The missing step

The constant coefficient of $Q_N$ is positive. Its coefficients at degrees $N^2+1$ through $2N^2$ are negative. The [crossing criterion](SurvivalCrossing.lean) asks for a split $r$ between 0 and $k=N^2$ such that

$$
\begin{aligned}
8^N c_{k,j}&\ge N^k\binom{2k}{j} &&(j<r),\\
8^N c_{k,j}&\le N^k\binom{2k}{j} &&(r<j\le k).
\end{aligned}
$$

The coefficient at $r$ can have either sign. Then $Q_N(s)/s^r$ is nonincreasing for $s>0$ by comparing terms separately. A pass at the first zero $p$ transfers to every larger coupling below $1/2$. Arbitrarily large sizes with such a split suffice for [single_of_crossings](SurvivalCrossing.lean). The endpoint is already known.

A [stronger test](SurvivalOrder.lean) asks for $(j+1)c_{k,j+1}\le(2k-j)c_{k,j}$ for $0\le j<k$. These are the coefficient inequalities for $2kP_k-(1+s)P_k'$. At $k=N^2$ this gives $Z_k(\alpha)\le Z_k(\beta)$ whenever $0<\alpha<\beta<1/2$. The [finite comparison](SurvivalBounds.lean) then gives

$$E_N(\beta)\le E_N(\alpha)+1/2.$$

Thus this stronger test at arbitrarily large sizes gives [monotonicity of the density](SurvivalLimit.lean) itself.

## Exact finite checks

The [C++ program](tally.cpp) computes the integers for all $1\le k\le N^2$. It stores one row per rotation orbit and weights the sum by orbit length. The ordinary coefficient equals $2^{N-1}N^k$. Each first comparison is an equality. For $3\le N\le 19$ the remaining 280,092 comparisons were strict. The program also checks the split directly at $k=N^2$. The residue in the output is for reproducibility only. All comparisons use full integers. A [second implementation](small.py) works in the full configuration space through $N=9$.

With the base Lean modules built, C++17, GMP and Python 3.10 or later, run from the project root in Bash.

~~~sh
d=extensions/survival
nice -n 10 c++ -O3 -std=c++17 "$d/tally.cpp" -lgmpxx -lgmp -o /tmp/b28-tally
nice -n 10 /tmp/b28-tally {3..19} > /tmp/b28-counts.log
diff -u "$d/records/counts.log" /tmp/b28-counts.log
nice -n 10 python3 -B "$d/small.py" /tmp/b28-counts.log
nice -n 10 python3 -B "$d/diagonal.py"
nice -n 10 lake env python3 -B "$d/check.py"
~~~

The [audit and replay](records/replay.log) cover 267 declarations in 15 modules and 60 axiom lists. These include the five prerequisites from the [single-occupation argument](../single/README.md).

## A limit on entrywise comparisons

A separate [exact calculation](diagonal.py) rules out an entrywise shortcut. Let $t=2s$, and use the scaled odd Hamiltonian $H$ of the [inverse comparison](../green/README.md). At the fully occupied state of the 11-site ring, the diagonal entry of $Nt^2H^{-1}$ lies in $(10536,10537)/10^6$ at $t=3/20$ and in $(10626,10627)/10^6$ at $t=4/25$. It increases. The fully occupied state is a singleton rotation orbit, so the diagonal can be computed on the 94-dimensional quotient by the ratio of two principal determinants. The script uses fraction-free elimination. The extra factor $t^2$ is essential here. The earlier comparison for $H^{-1}$ is unaffected.
