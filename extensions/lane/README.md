# A row at a time in the Lean kernel

[Eight bits](LaneSize8.lean) · [Nine bits](LaneSize9.lean) · [General checker](LaneCheck.lean) · [Independent kernel replay](records/replay.log)

For the signed one-pin ground value $s_n(t)=t\,\mathrm{signal}(t,n)$, [strict_range](LaneRange.lean) proves strict increase on $[0.098,0.174]$ at $n=8,9$. The [earlier integer proof](../conetest/README.md) covers $1\le n\le 7$. The two couplings can be chosen independently anywhere in the interval. The comparison at unbounded sizes remains open.

## Matrix witness

The row data for [eight](LaneData8.lean) and [nine](LaneData9.lean) free bits give nonnegative matrices $Y$ of natural numbers. Use $X=Y/10^{10}$. With $C(t)$ the one-pin charge, $l=98/1000$, $r=174/1000$ and $\Gamma$ its direction, define the integer matrices

$$
 U_a=1000 C(a)Y,\qquad
 H_{ij}=\max\{(U_l)_{ij}, (U_r)_{ij}\}.
$$

The checker verifies $H_{ij}+H_{ji}<10^{13}\Gamma_{ij}$ for **every** pair. The [two-coupling proof](../conetest/ConeTestCompare.lean) then applies. Here are the smallest integer margins.

| Free bits | Entries | Minimum margin |
| ---: | ---: | ---: |
| 8 | 65,536 | 10,156,502 |
| 9 | 262,144 | 8,874,404 |

The numerical search used nonnegative variables at every matrix entry. It minimized the sum of squares of positive parts of violations of the four endpoint inequalities, with a positive margin before rounding. Neither the optimizer nor any floating-point calculation is part of the proof.

## How the kernel can check a row in one product

In [LaneDigits](LaneDigits.lean), a row is a natural number written in base $2^{64}$. Recursively, the first half of the digits has a zero first bit, the second half has a one first bit, and both halves have the same internal order. The first half occupies the lower part of the number. The [packing lemmas](LanePack.lean) give both inverse identities.

Because the [integer charge operation is linear](LaneLinearity.lean), applying it to a vector of packed rows computes all columns at once. Adding $2^{63}$ at each digit position allows negative entries. For each input digit at most $10^{13}$, the [absolute bound](LaneBounds.lean) before shifting is

$$
 (n+1)\,2174\,10^{13}<2^{63}\qquad (n\le255).
$$

This proves that no output can carry or borrow across a digit boundary. The same argument applies to the [scaled identity](LaneDiagonal.lean) for reading $10^{13}\Gamma$. In the [entry check](LaneCheck.lean) both sides have the same total shift. Lean proves that passing this calculation implies the original certificate entry by entry.

## Verification

The [audit](LaneAudit.lean) covers 34 theorem statements. The independent replay checked 285 declarations across 28 modules. Its three excluded entries are the compiler-generated recursion helpers for `applyInt`, `index` and `allRows` in the prerequisite certificate library. The kernel checks their mathematical definitions and all certificate theorems. The finite proofs use kernel reduction.

Follow the [synthesis guide](../synthesis/README.md) through the zero interval at $0.098$ with the pinned Lean version. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/lane/check.py
~~~

The optional `--lake` argument selects another directory with the prerequisite outputs. Allow extra memory for the nine-bit check.
