# Detecting a return with a single prescribed move

Use a cut with $n$ free bits and set $t=1/\alpha-2$. Consider two path counts $P_j$ and $R_j$ of length $2k$ with $j$ marked steps, defined below. [Hinge.forced](HingeReturn.lean) proves the following necessary condition for a return to positive density after the first zero.

For **every sufficiently large** $n$, and then for **every sufficiently large even** $k$ depending on $n$, there are indices $i<j\le 2k$ with

$$
 R_{i+1}<P_i,\qquad P_j<R_{j+1}.
$$

Consequently, a single transition would follow from excluding such pairs for arbitrarily large $n$ and, at each of those cuts, arbitrarily large even $k$. This last step is open. The dependence of the length on the cut matters. Testing one length per cut does not establish the hypothesis.

## Two counts

Start and finish at arbitrary strings of $n$ bits. Ignore toggles beyond the last bit. Retain all multiplicities, even when a toggle does nothing. The allowed steps are the [integer matrices](../pinrow/PinRowWalk.lean) below.

* One unmarked stay is always available. For each bit $i$ there are four additional unmarked moves. If bit $i$ is set, toggle the next two bits. Otherwise stay.
* For each bit $i$ there are two marked moves toggling bits $i,i+1$. When bit $i$ is clear there are four further marked stays.

$P_j$ counts paths with those steps alone. For $R_j$ insert one mandatory toggle $J$ of the first two bits between steps $k$ and $k+1$. It costs no marks and uses none of the $2k$ steps.

Let $W(t)$ be the sum of the unmarked matrix and $t$ times the marked matrix. With $\mathbf 1$ the vector of ones, set $v=W(t)^k\mathbf 1$. Reversibility gives the [polynomials](HingePairs.lean)

$$
 P(t)=v^\top v,\qquad R(t)=v^\top Jv,\qquad S(t)=tP(t)-R(t).
$$

The coefficients at degree $i+1$ of $S$ are $P_i-R_{i+1}$, with $R_{2k+1}=0$. The constant term is nonpositive. [Excluding pairs](HingeInversion.lean) is exactly the existence of a pivot $m$ with coefficients nonpositive before $m$ and nonnegative from $m$ onward. Zeros on either side are allowed. For $0<t<r$, [termwise comparison](HingeChange.lean) then gives

$$
 r^m S(t)\ \le\ t^m S(r).
$$

## Why the comparison detects a transition

Write $D(t)$ for the cut charge and $T$ for the toggle of the first bit. The ground vector $u$ of $D^2$ is strictly positive, normalized, and satisfies $Du=su$ for a signed eigenvalue $s$. The identity $DT+TD=2(tI-J)$ gives

$$
 t-u^\top Ju=s\,u^\top Tu,\qquad u^\top Tu>0.
$$

As $k$ tends to infinity through even integers, $v$ divided by the corresponding power of the leading eigenvalue converges to $(u^\top\mathbf 1)u$. Thus [the sign of the signal](HingeLimit.lean) agrees eventually with that of $s$ whenever $s\ne 0$.

If a positive parameter $t$ is a root at cut $n$, the signed eigenvalue at cut $n+1$ is strictly positive there. At a larger parameter $r$ of zero bulk density the signed eigenvalue is strictly negative at every cut. The two signs contradict the pivot inequality for long paths at $n+1$. In particular, [excludes_zero](HingeReturn.lean) uses a single cut with arbitrarily long successful tests to prove positive bulk density beyond the preceding first root. For the full necessary condition one applies the same sign argument to the successive roots in the [chain forced by a return](../turn/TurnChain.lean).

## Reproducible finite evidence

The [integer program](mid.cpp) checked all coefficients in 29 tests. It also checked $0<R_i\le P_i$ through degree $2k$ and the stronger adjacent comparisons

$$
 R_{i+2}P_i<R_{i+1}P_{i+1}\qquad (0\le i\le 2k-2).
$$

The [linear](records/linear.txt) and [quadratic](records/square.txt) tables give $n,k$, the first $q$ with $R_q<P_{q-1}$, the number of strict adjacent comparisons, and $P_{q-1}\bmod 1000000007$. For instance $n=17,k=36$ has $q=34$ and 71 strict comparisons. The residue helps compare runs. The program tests inequalities on the full integers. The encoding stores a polynomial in base $2^b$, where $b=n+1+2k\lfloor 1+\log_2(1+10n)\rfloor$. Indeed, each coefficient is at most the sum at $t=1$, bounded by $2^n(1+10n)^{2k}$. An [independent recurrence](examples.py) checks the table entries through $n=7$ without packing.

From this directory with GMP and a C++17 compiler, run

~~~sh
nice -n 10 g++ -std=c++17 -O3 mid.cpp -lgmpxx -lgmp -o mid
nice -n 10 ./mid $(awk '{print $1,$2}' records/linear.txt) | diff - records/linear.txt
nice -n 10 ./mid $(awk '{print $1,$2}' records/square.txt) | diff - records/square.txt
nice -n 10 python3 -B examples.py
~~~

## Lean verification

The [audit](HingeAudit.lean) covers all 32 new theorems. The [kernel replay](records/replay.log) verifies 375 declarations across 33 modules. The proofs are independent of the finite computations. From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/hinge/check.py
~~~
