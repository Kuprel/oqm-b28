# Two equal counts in a path of length twice the square of the ring size

[Pairing paths](BoxesSquares.lean) · [Lower bound](BoxesPass.lean) · [Energy test](BoxesEnergy.lean) · [Rectangles](BoxesCorners.lean) · [Small window](BoxesWindow.lean) · [Monotonicity](BoxesOrder.lean) · [Replay](records/replay.log)

Fix a ring of $N=n+3$ sites. Count paths with the two types of marks of the [two-direction walk](../duo/README.md). Sum over all initial and final odd configurations. Write $c_{ij}$ for the number of paths with $i$ forward marks and $j$ reverse marks. Use

$$
 k=N^2,\qquad L=2k,\qquad m=\left\lfloor\frac{2(L+1)}{25}\right\rfloor.
$$

**Sufficient condition for a single transition.** Use paths of length $L$. For arbitrarily large $N$, prove the following $m^2$ inequalities, all at that same size.

$$
 c_{i,j}c_{i-1,j-1}\le c_{i-1,j}c_{i,j-1}
 \qquad(1\le i,j\le m).
$$

[Lean proves the implication](BoxesWindow.lean), using the lower bound $p\ge23/50$ on the first zero. The [known lower bound](../synthesis/B28Verified.lean) is stronger. The unbounded-size hypothesis is still open. The integer computations below supply finite examples only.

## One coefficient at a time

For $11/24\le\alpha\le1/2$ put $j=\lfloor(L+1)(1-2\alpha)\rfloor$. The test is

$$
 \left(N^k\binom Lj\right)^2\le 2^{67N}c_{jj}.
$$

* At zero density it [passes at every size](BoxesPass.lean).
* A pass gives $Ne(\alpha)<13$. In particular, passing for arbitrarily large sizes is equivalent to zero density.
* A [single failure](BoxesEnergy.lean) proves positive density.

Here is how the test arises. Let $a_j$ be the count of paths of length $k$ with $j$ marks in total. Let $v_{u,i}$ count those starting at $u$ with $i$ forward and $j-i$ reverse marks. For each fixed $(u,i)$ one can reverse a path, swapping its two counts, and concatenate with a second path starting at $u$ in the same class. The resulting paths have $j$ marks of each type. Different classes have disjoint images. Thus

$$
 a_j^2=\left(\sum_{u,i}v_{u,i}\right)^2
 \le 2^{N-1}(j+1)\sum_{u,i}v_{u,i}^2
 \le 2^{N-1}(j+1)c_{jj}.
$$

The [formal proof](BoxesFlip.lean) splits a product of two polynomials at the middle step and uses the transpose rule. The [one-count test](../central/README.md) gives $N^k\binom Lj\le 2^{32N}a_j$ at zero density. Now $j+1\le L+1\le4^N$ gives the stated exponent.

For the converse put $x=1-2\alpha$. The mass contributed by the balanced term at $\alpha$ is

$$
 c_{jj}N^{-L}\big[x^j(1-x)^{L-j}\big]^2.
$$

A pass bounds this from below by $2^{-67N}$ times the squared binomial probability at its mode. This probability is at least $1/(L+1)$. Thus the [total mass](BoxesMass.lean) is at least $2^{-71N}$. Its logarithm is at most $N(\log 2-4E_N(\alpha))$, so $E_N(\alpha)\le 18\log 2$. The [finite energy estimate](../tilt/TiltError.lean) gives the claimed bound on $Ne(\alpha)$. The endpoint $\alpha=1/2$ follows directly.

## What a second transition would force

Suppose $p<\beta\le1/2$ and $e(\beta)>0$. Write $j=\lfloor(L+1)(1-2p)\rfloor$, $i=\lfloor(L+1)(1-2\beta)\rfloor$. For **every** size satisfying $N e(\beta)\ge13$ we would have the strict reversal

$$
 \binom Li^2 c_{jj}>\binom Lj^2 c_{ii}.
$$

Indeed the test must pass at $j$ and fail at $i$. But $i\le j\le m$. The adjacent comparisons extend to all rectangles by [positivity inside the support triangle](BoxesTriangle.lean). The two rectangles with corners $(0,i),(j,j)$ and $(i,0),(j,i)$ give the opposite inequality since the two axes are binomial rows. This [transfer](BoxesAxis.lean) is all that the interval proof needs.

A stronger sufficient condition uses paths of length $k$ and adjacent comparisons throughout $i+j\le k$. Pairing opposite corners gives [nonpositive covariance](BoxesPair.lean) at every pair of weights. If the full condition holds at arbitrarily large sizes, the [density is nonincreasing](BoxesOrder.lean) throughout the open coupling interval.

## Verification

The [axiom audit](BoxesAudit.lean) covers all 55 new theorems. The Lean kernel replay checks 1179 declarations across 95 modules. With the base library built, run the following at the repository root.

~~~sh
nice -n 10 lake env python3 -B extensions/boxes/check.py
~~~

The [C++ counts](colors.cpp) use GMP. Each row gives $N$, final length, final cutoff, number of rotation orbits, number of positive entries checked for symmetry, number of normalized row comparisons, number of adjacent boxes and two residues modulo $10^9+7$. For final cutoff $h$, the residues are $c_{h,0}$ and $c_{\lfloor h/2\rfloor,\lfloor h/2\rfloor}$. The counts and comparisons use full integers. Only the last two reporting fields are reduced modulo the prime.

| Run | Sites | Lengths $l$ | Cutoff at $l$ | Strict box comparisons |
| --- | --- | --- | --- | --- |
| [Full](records/all.txt) | 3–14 | $1$ to $N^2$ | $l$ | 3,181,870 |
| [Window](records/window.txt) | 3–17 | $1$ to $N^2$ | $\lfloor2l/25\rfloor$ | 141,272 |
| [Doubled length](records/central.txt) | 3–16 | $1$ to $2N^2$ | $\lfloor2(l+1)/25\rfloor$ | 779,036 |

Each run checks strict inequality at every adjacent box inside the support and $i c_{ij}<(l+1-i)c_{i-1,j}$ at the same indices. The runs overlap. They are separate numerical checks outside Lean.

The program groups initial states by rotation and stores the first index as digits of a large integer. At most $4N$ choices are available per step from each state, so the total over all marks and states at length $l$ is at most $2^{N-1}(4N)^l$. The digit width exceeds the bit requirement for every intermediate coefficient. Dropping terms above the cutoff for the **final** length is valid because both counts only increase. The [independent check](examples.py) counts paths forwards, using every state, without digit packing, for $N\le7$. It also checks the format, orbit counts, numbers of comparisons and first residue for every size.

From this directory in Bash with a C++17 compiler and GMP development headers, run

~~~sh
nice -n 10 python3 -B examples.py
nice -n 10 g++ -std=c++17 -O3 colors.cpp -lgmpxx -lgmp -o /tmp/b28-colors
nice -n 10 /tmp/b28-colors all {3..14} | diff -u records/all.txt -
nice -n 10 /tmp/b28-colors window {3..17} | diff -u records/window.txt -
nice -n 10 /tmp/b28-colors central {3..16} | diff -u records/central.txt -
~~~
