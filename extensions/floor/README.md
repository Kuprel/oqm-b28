# Positive density through 0.46013

[Main theorem](FloorTotal.lean) · [Interpolation](FloorInterval.lean) · [Matrix inequality](FloorBound.lean) · [Kernel replay](../../verification/lean438/Floor.log) · [Independent calculation](verification.log)

The first zero satisfies $p>0.46013$. In fact $e(\alpha)>10^{-55}$ on the whole interval $[0,0.46013]$. The Lean theorem *Theory.SpinAdvance.covered* proves the density estimate. Theorems *pauli* and *zero_gt* give the corresponding limit and strict bound in the Pauli convention.

## Extending the last interval

The [fifteen-site test](../../checks/spin/README.md) through $0.4601$ supplies a real symmetric witness $A$. With $R$ the charge on the open block and $Y$ a fourteen-site boundary operator, the required inequality is

$$
(RA+AR)/2+Y\otimes I-I\otimes Y \succeq I .
$$

We keep $A$ and choose a new $Y$. The two endpoint inequalities suffice because the open charge depends affinely on $\alpha$. Interpolate $Y$ between the endpoints, add the translated inequalities and use cancellation of the boundary terms as in Proposition 4 of the [original paper](../../output/pdf/kitaev-bound.pdf). The two endpoints used for this interpolation are $0.4601$ and $0.46013$.

Let $b_0,b_1$ denote the unscaled boundary arrays stored for $0.46001$ and $0.4601$. The new input [correction.gz](correction.gz) stores the upper triangle of a symmetric matrix $C$ of order 4,096. The entries are signed little-endian 64-bit integers in row order, including the diagonal. With $k=3$ the new endpoint and its reduced boundary are

$$
\alpha_+=0.4601+\frac{0.00009}{k},\qquad b_+=b_1+\frac{b_1-b_0}{k}+C .
$$

We found $C$ numerically by adjusting the boundary along directions with small eigenvalues. Extrapolation gives a candidate. The proof tests the new inequality in its own right.

## The integer calculation in Lean

Use the [normalization of the original proof](../../checks/spin/lean/Entries.lean), which multiplies the stored witness and boundary arrays by eight. Write $T(\alpha,b)$ for its reduced matrix with the unit margin already subtracted and with boundary array $8b$. Set $b_v=b_0-k C$. Affineness gives the identity

$$
kT(\alpha_+,b_+)= 4 T(0.4601,b_1)-T(0.46001,b_v).
$$

No positivity at $b_v$ is needed. [FloorData](FloorData.lean) loads the auxiliary array and one new Gram factor. The generator rounds the diagonal down. For each row $i$ we can retain an extra diagonal contribution $D_{ii}$ of zero, $2^{71}$ or $2^{72}$. This permits a larger scale without changing the tolerance on any other entry. [FloorRow](FloorRow.lean) checks the entry bounds for $8b_v$ and each packed residual. For a diagonal matrix $D$ with these entries, take $s=912729524480420523$ and $r=10596137$. It suffices to check

$$
\big|[s(kT(\alpha_+,b_+)-rI)-G G^\mathsf{T}-D]_{ij}\big|\le 2^{70}
\qquad (0\le i,j<8192).
$$

Indeed, $sr\ge8192\cdot 2^{70}$, so the error cannot exhaust the reserved diagonal. The code symmetrizes the error and then uses $D\succeq0$. Lean chooses the diagonal entries itself by testing packed rows. It checks the error in both directions on every entry. [FloorInterval](FloorInterval.lean) passes back to the full block and proves positivity throughout the new interval.

## Reproducing the checks

Run these commands from the repository root with the [project toolchain and cache](../../README.md#verify-the-proofs), Python 3.11 or later, and a C++17 compiler. The first command supplies the existing modules under `.lake/theorem1/out`. It can be omitted if the same sources have already been checked there.

```sh
nice -n 19 lake env python3 -B checks/theorem1.py --jobs 3
nice -n 19 lake env python3 -B extensions/floor/check.py --jobs 3
nice -n 19 bash extensions/floor/check.sh "$PWD"
```

The second command proposes a Gram factor, generates 32 batches of 256 row proofs, checks the result, audits the four theorems and replays the new modules. The generated data stay in `.lake/floor/`. The scripts that propose the matrices are outside the proof. Lean checks the entries it uses.

The last command runs a separate integer test compiled with signed overflow checks. It computes the scaled Gram products with two digits per entry, with radix $2^{50}$. In the scaled units each off-diagonal error is less than $2^{30}$ while every diagonal residual exceeds $8192\cdot 2^{30}-1$. Strict diagonal dominance gives the inequality. The row slack reported in the log is a lower bound. It uses the original unscaled witness and rounds the extrapolated part $(b_1-b_0)/k$ to the nearest integer, breaking ties away from zero, before adding $C$. This supplies a second choice of boundary at the same rational endpoint.
