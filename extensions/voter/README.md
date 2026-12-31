# Does a directed step help more at the beginning?

[Directed move](VoterStep.lean) · [Endpoint identities](VoterEnds.lean) · [Sufficient conditions](VoterCriterion.lean) · [Necessary pattern for a return](VoterReturn.lean) · [Replay record](records/replay.log)

Let $p$ be the first zero of the energy density $e$. If $e$ becomes positive again above $p$, moving a particular step from the start of a walk to a later position must increase certain counts. The increases must be large and frequent. Lean proves the implication. Proving a bound on those increases for arbitrarily large rings remains open.

## The directed step

Use the [marked walk](../survival/README.md) on the $M=2^{N-1}$ configurations with an odd number of occupied sites on a ring of $N\ge3$ sites. All matrices count choices without dividing by $N$. Each of the following moves has one choice of site $v$ and is idle if $v$ is empty.

* The ordinary move $A$ flips $v+1$ and $v+2$ if $v$ is occupied.
* The directed move $T$ flips $v$ and $v+1$ if $v$ is occupied. It clears $v$ and toggles the next site.

In domain-wall coordinates the second move copies a neighboring spin. The marked matrix is [exactly](VoterTranspose.lean) $T+T^\mathsf{T}$. Indeed a pair can be flipped once in the sum of the two directions, and each empty site contributes two idle choices. With $h$ the vector of ones write

$$
K=A+s(T+T^\mathsf{T}),\qquad P_L=h^\mathsf{T}K^L h,\qquad c_{L,j}=[s^j]P_L .
$$

Set $k=L-1$ for $L\ge1$. Insert one directed move after $i$ other moves and count only marks among the $k$ other moves.

$$
Q_i=h^\mathsf{T}K^i T K^{k-i}h,\qquad q_i(j)=[s^j]Q_i,\qquad 0\le i\le k .
$$

The [derivative](VoterDerivative.lean) picks out one marked step. Summing both orientations gives twice the same sum by reversing the paths. At the two ends use $Th=Nh$, $Ah=Nh$ and the [one-step loss identity](../returns/README.md). Together these give

$$
P_L'=2\sum_{i=0}^k Q_i,\quad Q_k=N P_k,\quad
P_L=N(1+s)P_k+s Q_0=(1+s)Q_0+M s D_k .
$$

Here $D_k$ counts walks with a single occupied site at each end, allowing the sites to differ. Write $d_{k,j}=[s^j]D_k$.

## Comparisons that would suffice

Define $B_i(j)=q_i(j)+q_i(j+1)$. The [coefficient identities](VoterCompare.lean) are

$$
c_{L,j+1}=B_0(j)+M d_{k,j},\qquad
2\sum_{i=0}^k B_i(j)=(j+1)c_{L,j+1}+(j+2)c_{L,j+2}.
$$

Consequently the test

$$
\sum_{i=0}^k B_i(j)\le L\big(B_0(j)+M d_{k,j}\big)
\qquad(3\le j<k)
$$

is equivalent to the [adjacent count test](../survival/SurvivalOrder.lean) at length $L$. The other indices follow from the [first four comparisons](../returns/ReturnStrict.lean). For $L=N^2$ at arbitrarily large $N$, **any one** of the following would imply $e=0$ throughout $[p,1/2]$ by [VoterCriterion](VoterCriterion.lean).

1. The displayed sum test holds.
2. For $3\le j\le k$, $q_i(j)\le q_0(j)$ for every $i$.
3. For $3\le j\le k$, $q_{i+1}(j)\le q_i(j)$ for every $i<k$.

The third condition implies the second and the second implies the first.

## A necessary pattern for positive density above the first zero

Use the [growth grid](../growth/README.md) with $N=36m^2$, $L=N^2$, $H=216m^3$ and $c_b=c_{L,b}$. The last passing sample $J$ is the largest $0\le a\le m$ such that $2^{32N} c_{Ha}\ge N^L\binom{2L}{Ha}$. The lower bound $11/24\le p$ used in the proof follows from the [strict bracket](../neighborhood/OpenBracket43.lean).

Count pairs $(b,i)$ with $2\le b\le L/6$, $0\le i<L$ for which

$$
8d B_i(b-2) > 8d B_0(b-2)+c_b .
$$

Write $R_{m,d}$ for their number. The theorem [return_positions](VoterReturn.lean) shows that if $e$ becomes positive again on $[p,1/2]$, there is a **fixed integer** $d\ge4$ such that, for **every** $m\ge8d$,

$$
96d^2 R_{m,d}> L^2 .
$$

In fact there is an integer $0<a<a+\lfloor m/d\rfloor<J$ such that for every $b$ from $Ha$ through $H(a+\lfloor m/d\rfloor)$ inclusive, more than $L/(8d)$ positions pass the strict test. In particular [single_of_few](VoterReturn.lean) would settle the transition if for each $d\ge4$ one can find even one $m\ge8d$ with $96d^2 R_{m,d}\le L^2$.

To see the numerical constants, the [forced run](../growth/GrowthReturn.lean) satisfies

$$
2d b c_b> 2d(2L+1-b)c_{b-1}+L c_b .
$$

Use the formula for the sum of $B_i$ to get $8d\sum_i B_i(b-2)>L(8d c_{b-1}+2c_b)$. At a position failing the strict test the summand $8dB_i$ is at most $8d c_{b-1}+c_b$. At every position it is [bounded](VoterBounds.lean) by $8d(c_{b-1}+c_b)$ because tagging a directed step gives a subset of marked choices. [Counting positions](VoterMany.lean) gives the lower bound $L/(8d)$, and [counting indices](VoterRows.lean) gives at least $L/(12d)$ consecutive indices.

## Verification

The namespace is `Theory.KitaevPauli.Ring.Voter` with $n=N-3$ in Lean. The [audit](VoterAudit.lean) covers 54 theorems. Kernel replay checks 1239 declarations across 95 modules. No finite data are used by Lean. With the base library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/voter/check.py
~~~

### Separate exact counts

[move.cpp](move.cpp) tests every adjacent pair of positions at $L=N^2$ and every $1\le j<L$. The constant coefficient agrees at all positions. The [record](records/positions.log) shows strict decreases in all $\sum_{N=4}^{16}(N^2-1)^2=240799$ comparisons. The restriction on size matters. For $N=3$ and $L=3$ one has $q_0(1)=456<468=q_1(1)$, and even the length $9$ test has increases.

The C++ program uses one representative per rotation orbit, weights the initial orbit by its size and packs coefficients into GMP integers with base greater than $M(4N)^L$. This bounds the total number of choices before extracting a coefficient, so there are no carries. The output field `k` denotes the full length $L$. The checksum only summarizes the data. Comparisons and identity checks use exact integers. [small.py](small.py) checks all entries on [selected small instances](records/small.log) using uncompressed states and direct propagation.

Run with a C++17 compiler, GMP and Python 3.10 or later. Allow about 13 GiB of memory for the last size.

~~~bash
cd extensions/voter
work=$(mktemp -d)
nice -n 10 g++ -std=c++17 -Wall -Wextra -Werror -O3 move.cpp -lgmpxx -lgmp -o "$work/move"
nice -n 10 "$work/move" {3..16} 2>"$work/positions.log"
cmp "$work/positions.log" records/positions.log
nice -n 10 python3 -B small.py "$work/move" >"$work/small.log"
cmp "$work/small.log" records/small.log
nice -n 10 "$work/move" --show 3 3
~~~
