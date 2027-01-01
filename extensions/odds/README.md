# Both restoration endpoints from one row of walk counts

[Integer definitions](OddsCounts.lean) · [Rational couplings](OddsRational.lean) · [Endpoints](OddsReadout.lean) · [Separation](OddsWidth.lean) · [Equivalence](OddsTest.lean) · [Replay](records/replay.log)

The periodic ground energy density $e$ has a first zero $p$ in $[0,1/2]$. Let $p_0$ be the left endpoint of the largest interval $[p_0,1/2]$ on which it vanishes. The single-transition question asks if $p=p_0$. The theorems below recover **both** numbers from the same integer table, without assuming they coincide.

## Count one walk

Use $n>0$ bits and $k$ steps. Set bits are occupied. Omit flips outside the string. Starts are specified and ends are free. Keep every copy and loop.

* An ordinary step is a stay, or one of four copies of a site choice. If the selected bit is occupied, flip the following two bits. Otherwise stay.
* A forward step chooses a site. If its bit is occupied, flip that bit and the following bit. Otherwise stay. Reverse all these edges to obtain reverse steps. Use two copies of each forward and reverse step. These steps are marked.

Write $H_i$ for the number of walks with $i$ marks from the empty start, and $S_i$ for the analogous count summed over all singleton starts. See the [walk polynomials](../accum/AccumCount.lean). For each inspected index with $9k\le100i$ and $25i\le4k$, compare two integers

$$
 A_i=H_i+S_i,\qquad B_i=H_{i+1}.
$$

There are no distinguished marks or paired walks in this test.

## Read off two positions

Let $L$ be the **first** inspected index with $B_i\le A_i$ and $R$ the **last** with $A_i\le B_i$. A tie qualifies for both. [OddsRows](OddsRows.lean) uses zero as the default for an empty set. Both sets are nonempty for all sufficiently large cuts and then all sufficiently long walks at each cut.

[Theorem physical](OddsReadout.lean) proves

$$
 \frac{2-R/k}{4}\longrightarrow p,\qquad
 \frac{2-L/k}{4}\longrightarrow p_0 .
$$

For each error tolerance, one cut threshold works. Above it, each cut has a length threshold after which both estimates hold at every length. No limit at a fixed cut is required. The [finite root theorem](../../Kitaev/Cut/Transitions.lean) identifies $p_0=1/(2+\mathrm{rootLimit})$.

The [largest separation](OddsWidth.lean) therefore satisfies

$$
 \frac{\max(R-L,0)}{k}\longrightarrow 4(p_0-p).
$$

[Theorem single_iff](OddsTest.lean) is an equivalence. A single transition holds exactly when, for every positive integer $m$, there are arbitrarily large cuts and, at each of those cuts, arbitrarily large lengths with

$$
 m\max(R-L,0)< k .
$$

Under a single transition the inequality actually holds at all sufficiently large cuts and then all sufficiently large lengths. If the energy returns to positive values, the opposite inequality holds for a fixed $m$ throughout that tail. Establishing the sublinear separation remains open.

## An exact test at a prescribed coupling

Suppose $r=a/b$ with positive integers $a<b$ and take $\alpha=1/(2+r)$. Set

$$
 P=(4n-2)ab+2(n+1)a^2,\quad
 Q=(4n+2)b^2+(4n-2)ab+(n+1)a^2,\quad
 i=\lfloor kP/Q\rfloor .
$$

Use this index even outside the inspection range. [Theorem integer](OddsRational.lean) proves that $e(\alpha)=0$ exactly when **at each cut** $n>0$ every sufficiently large length has $A_i<B_i$. For positive energy, $A_i>B_i$ at every sufficiently large cut and then all sufficiently large lengths. Even $A_i\le B_i$ at arbitrarily large lengths for arbitrarily large cuts would suffice for zero energy. The [real version](OddsParameter.lean) holds for all $0<r<1$.

## Why the test works

For a cut let $D_n(t)$ be its signed charge, $s_n(t)$ its eigenvalue on the positive ground line, $W(t)$ the walk and $\lambda_n(t)$ its largest eigenvalue. Given $0<x<1$, let $t$ be the unique positive solution to $t\lambda_n'(t)/\lambda_n(t)=x$. [Theorem converges](OddsLimit.lean) gives

$$
 \frac{A_i}{B_i}\longrightarrow 1+s_n(t)
 \qquad (k\to\infty,\ i/k\to x).
$$

The denominator is eventually positive. The [Fourier estimate](OddsFourier.lean) and [one-walk local limit](OddsLocal.lean) give a common strictly positive factor for every starting state at both adjacent indices. The [empty row](OddsCounts.lean) of the charge gives the quotient. The convergence is [uniform](OddsUniform.lean) on compact subintervals for fixed $n$.

The polynomial $F_n(r)=(4n+2)+(4n-2)r+(n+1)r^2$ satisfies $\lambda_n(r)=F_n(r)-s_n(r)^2$. Hence at every zero of $s_n$ the mean fraction equals $\psi_n(r)=rF_n'(r)/F_n(r)$, precisely $P/Q$ at rational $r$. Both fraction maps are strictly increasing. Replacing one by the other fixes every crossing and [preserves the sign](OddsSign.lean) even if there are many roots.

The [first and last roots](OddsEnds.lean) bound the regions of opposite sign. Strict increase of $s_n$ with $n$ provides witnesses on nearby cuts. The [exclusion](OddsOutside.lean) and [existence](OddsInside.lean) arguments squeeze the two positions, since $\psi_n(r)\to 2r/(2+r)=2-4\alpha$.

## A quantitative check without the correction

At every inspected fraction $x=i/k$ write $z=\sqrt{2(n+1)e((2-x)/4)}$. The [simultaneous bound](OddsUniform.lean) gives, for all sufficiently large $n$ and then all sufficiently large $k$,

$$
 B_i>0,\qquad z-5 < A_i/B_i < 4z+13 .
$$

At a zero it gives the stronger $A_i/B_i<1+3/\sqrt{n+1}$. The [inverse fraction estimate](OddsShift.lean) controls how far the radius moves, and [the crossing argument](OddsCross.lean) handles the sign near a zero.

## Finite evidence

The [independent program](experiment.py) checks a stronger inequality using exact integers. It tests $A_{i+1}B_i>A_i B_{i+1}$ for every $0\le i<k-1$, over the entire row. The empty state has both ordinary and marked loops, so the denominators are positive. This would force all high indices to follow all low indices, with at most one tie. The [log](records/counts.log) covers 147,837 comparisons through 22 bits. The maximum length varies with the size and equals 16 at 22 bits. These checks establish no claim about unbounded sizes or lengths.

Reproduce the log from the repository root. The last cases need several gigabytes of memory.

~~~sh
nice -n 10 python3 -B extensions/odds/experiment.py \
  1:200 2:200 3:200 4:180 5:165 6:150 7:135 8:120 9:110 10:100 11:92 \
  12:84 13:78 14:72 15:64 16:56 17:48 18:42 19:36 20:30 21:22 22:16
~~~

A [second computation](compare.py) propagates counts forward, storing the coefficients separately. The [comparison log](records/compare.log) checks both methods against each other using the number of comparisons, the least determinant and a SHA-256 digest of every row of counts. This covers the full schedule up to six bits and lengths through 28 for seven to ten bits.

~~~sh
nice -n 10 python3 -B extensions/odds/compare.py
~~~

## Verification

The [audit](OddsAudit.lean) covers 95 statements. Independent kernel replay checked 1979 declarations across 236 modules. Follow the [synthesis guide](../synthesis/README.md) through the zero interval at $t=0.098$ with the pinned Lean version. Then run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/odds/check.py
~~~

Use `--lake` to choose another directory containing prerequisite outputs.
