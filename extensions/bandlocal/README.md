# A gap in the passing mark fractions

[Integer criterion](BandDense.lean) · [Consecutive failures](BandConsecutive.lean) · [All lengths](BandGap.lean) · [Replay](records/replay.log)

If the energy density ever becomes positive after its first zero, then at every sufficiently large chain size there must be an open interval of mark fractions where **every walk length fails**. The interval can depend on the chain size. This gives freedom to choose different walk lengths for different fractions in a test for a single transition.

## A test using only integers

At a cut with $n$ free bits, let $Z_i$ count pairs of walks with $k>0$ steps on each side and $i$ marks in total. The two starts are empty and a singleton, summed over the choice of singleton. Let $A_i$ and $B_i$ count ways to distinguish one forward mark on the singleton and empty sides, respectively. The [walk recursion](../accum/README.md) defines the three counts without any real parameters.

Fix an integer $m\ge 0$. Call $i/(2k)$ a passing fraction if its counts satisfy

$$
 B_i\le A_i + m\lfloor\log_2(n+1)\rfloor Z_i.
$$

The following would suffice for a single transition.

1. Take arbitrarily large $n$ using one fixed $m$.
2. For each such $n$, take arbitrarily large grid sizes $N$. Consider each integer $s\ge0$ with $98(2N)<1049s$ and $50000(s+1)<7973(2N)$.
3. Supply **one** passing example with $s k\le N i\le (s+1) k$ for each such $s$. Both $k$ and $i$ can depend on the cell. The example may be at any positive length.

[Theorem dense](BandDense.lean) proves the implication. Its hypothesis at unbounded sizes and grid resolutions remains open. The [localized version](BandDense.lean) allows the allowance multiplier to vary between neighborhoods of mark fractions.

## What a second transition would require

[Theorem necessary](BandConsecutive.lean) gives one common fraction $q=2r/(2+r)$, with zero bulk energy at $r$ and

$$
 98/1049 < q < 7973/50000.
$$

Fix a neighborhood $(a,b)$ of $q$ and any $m$. For every sufficiently large $n$ there are $0<x<y<1$ such that for every sufficiently large $k$, **all** indices with $x<i/(2k)<y$ fail, and their fractions lie in $(a,b)$. The width and length threshold can depend on $n$. Two consequences follow.

* [Integer blocks](BandReturn.lean) give a constant $B>0$ at each such cut, for which at least $k/B$ consecutive indices fail. All failures in this block persist on multiplying $k$ and $i$ simultaneously by any positive integer.
* [The all-length gap](BandGap.lean) follows by choosing a smaller open subinterval avoiding the finitely many fractions from the shorter walks. Every sufficiently fine regular grid has a [closed cell](BandCell.lean) in this gap. The [missing cell theorem](BandDense.lean) records this with integer inequalities.

## Proof of the consecutive block

For a fixed positive weight $t$ and excess allowance $d=m\lfloor\log_2(n+1)\rfloor$, let $F_i=B_i-A_i-dZ_i$. Let $\lambda(t)$ be the Perron eigenvalue of the walk and let $a(t)$ denote the mean mark fraction.

The [Gaussian limit](../saddle/README.md) controls the centered signed polynomial at angles $y/\sqrt{k}$. For $|i-2ka(t)|\le 1$ the remaining [rounding phase](BandIndex.lean) tends to one. The [arc estimate](../pairdecay/README.md) gives an [integrable bound](BandEnvelope.lean) proportional to $1/(1+cy^2)$ with $c>0$. Fourier inversion and dominated convergence prove a [local limit](BandLimit.lean) for

$$
 2\pi\sqrt{k}\,\frac{F_i t^i}{\lambda(t)^{2k}} .
$$

This limit is strictly positive when the expected excess is eventually greater than $d+1$. The [return theorem](../cascade/README.md) forces that condition on an interval of couplings. Each nearest index therefore [fails and has sufficient weight](BandFailure.lean) for localization. A [Baire argument](BandUniform.lean) makes the length threshold uniform on a smaller interval. The mean fraction increases continuously and strictly there, so every intervening index occurs. The [localization bound](../cluster/README.md) puts the entire block in the prescribed neighborhood.

## Verification

The [audit](BandAudit.lean) covers 53 theorem statements. Independent replay checked 1612 declarations across 183 modules, including prerequisites above the verified bound libraries. Follow the [synthesis guide](../synthesis/README.md) through the zero interval at $0.098$ with the pinned Lean version. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/bandlocal/check.py
~~~

The checker accepts `--lake` for an alternate directory containing the prerequisite outputs.
