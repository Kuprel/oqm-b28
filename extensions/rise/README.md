# Positive density through 0.460135

[Lean proof](RiseTotal.lean) · [Kernel replay](../../verification/lean438/Rise.log) · [Integer check](check.cpp) · [Recorded result](verification.log) · [Previous interval](../floor/README.md) · [Local reduction](../../checks/spin/README.md)

The exact fifteen-site test gives $e(\alpha)>10^{-55}$ for $0.46013\le\alpha\le0.460135$. Together with the estimate through the left endpoint this implies $p>0.460135$ for the first zero of the energy density.

## Why two endpoint checks suffice

Write $R$ for the charge with the periodic link removed. At each endpoint the test establishes

$$
(RA+AR)/2 + Y\otimes I-I\otimes Y \succeq I .
$$

The same symmetric fifteen-site operator $A$ appears in both inequalities. The two fourteen-site boundary terms $Y$ need not agree. Interpolating them affinely proves the inequality on the entire interval. The construction enforces the three anticommutation identities of the [spin reduction](../../checks/spin/README.md#from-the-local-matrix-to-a-strict-bound). Summing translates leaves a bounded boundary term. The argument of Proposition 4 in the [original paper](../../output/pdf/kitaev-bound.pdf) gives $e\ge1/(58 V^2)$ for any $V\ge\|A\|$. Here $V=32768\cdot3\cdot 2^{71}$ suffices by the coefficient bounds.

The [previous estimate](../floor/README.md) changes the boundary alone. This certificate also varies the witness between the old interval and the new one. The search changed the skew matrix that determines $U$ while keeping $S$ fixed. Only the final integers enter the proof.

## Integer verification

The three numbered files form one gzip stream. In the [original format](../../checks/spin/README.md) the header is `13 1000000 460130 460135`. The checker reconstructs the required symmetries and forms the matrix $H$ of order 8,192. It is twice the denominator times the reduced local matrix after subtracting the unit margin. For each endpoint choose $c=\lfloor(2^{109}-1)/\max_i H_{ii}\rfloor$. Put $T=2^{50}$ and $\eta=2^{30}$. The code constructs a lower triangular integer matrix $G$ and certifies

$$
cH=GG^{\mathsf T}/T+E,\quad |E_{ij}|<\eta\quad(i\ne j),\qquad E_{ii}>8192\eta-1.
$$

To compute $G_{ij}$ for $j<i$, subtract the floor of the partial dot product divided by $T$ from $cH_{ij}$. Multiply the result by $T/G_{jj}$ and round to the nearest integer. The floor costs less than one unit, and the rounding costs at most $G_{jj}/(2T)<2^{29}$ since the checker requires $0<G_{jj}<2^{80}$. The diagonal step subtracts $8192\eta$ before rounding a square root down. Thus $E$ is strictly diagonally dominant with positive diagonal. This proves $H\succeq0$.

The dot product uses two digits $x=x_1 T+x_0$ with $0\le x_0<T$ and $|x_1|\le2^{30}$. Over 8,192 terms the low sum is less than $2^{113}$. The two remaining sums use unsigned arithmetic modulo $2^{128}$. After division by $T$ the exact floor has absolute value less than $2^{124}$, so its residue determines the signed result.

## Lean verification

[Theorem `Theory.SpinRise.pauli`](RiseTotal.lean) gives $e(\alpha)>10^{-55}$ on $[0,0.460135]$. The proof joins the earlier bound to a new interval for the same periodic Hamiltonian. The four audited results include the strict lower bound on every nonnegative zero.

The Lean calculation multiplies all witness and boundary coefficients by 104. It verifies a new integer Gram factor at each end of the interval. To reuse the packed row format with denominator $100000$, write $b_0,b_1$ for the scaled boundary arrays at $0.46013$ and $0.460135$. Form $b_v=3b_0-2b_1$. For the affine local operator with the common scaled witness,

$$
3T(0.46013,b_0)-T(0.46012,b_v)=2T(0.460135,b_1).
$$

No estimate at $0.46012$ is needed for this witness. [The interpolation proof](RiseInterval.lean) derives the right endpoint from this identity.

Let $P$ denote the integer target at the right endpoint with denominator $200000$, including the margin subtraction. [The row checker](RiseRow.lean) and [its proof](RiseBound.lean) bound the absolute value of every entry of

$$
2^{55}(P-2^{28}I)-G G^{\mathsf T}-D
$$

by $2^{70}$. Here $D$ is diagonal with entries in $\{0,2^{71},2^{72}\}$. The reserved diagonal is $2^{83}=8192\cdot 2^{70}$ in the same units. After symmetrization it covers the full row error. The left endpoint uses the original packed verification at scale $2^{56}$ with reserve $2^{27}$. The [factor generator](factor.py) supplies proposals. Lean checks their bounds on all 8,192 rows at each endpoint.

## Reproducing the checks

For the Lean proof, first [verify the previous interval](../floor/README.md#reproducing-the-checks). Then run the following command from the repository root. Use `--jobs 1` if memory is limited.

```sh
nice -n 19 lake env python3 -B extensions/rise/check.py --jobs 3
```

The command prepares the binary data, checks the proof and replays its declarations. Repeating it with `--prepared` reuses the generated matrices in `.lake/rise`. The proof checks them again.

For the separate integer verification, use Bash, gzip and a C++17 compiler supporting signed and unsigned 128-bit integers.

```sh
nice -n 19 bash extensions/rise/check.sh "$PWD"
```

The script rebuilds the verifier with signed overflow checks, reads all three parts and requires the two specific endpoints with unit local margin. Each endpoint has row slack greater than $2^{30}-1$. No floating-point calculation is needed.
