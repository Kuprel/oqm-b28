# Periodic comparison at eleven sites in Lean

[Energy theorem](GreenPackEleven.lean) · [Eight batches](GreenPackN11.lean) · [Input construction](GreenPackGenerate.lean) · [Axiom audit](GreenPackAudit.lean) · [Kernel replay](records/replay.log)

The theorem `energy11` proves, on the physical eleven-site ring, that

$$
 \alpha^2 E_{11}(\beta)\le\beta^2 E_{11}(\alpha)
 \quad\text{whenever}\quad 0<\alpha<\beta<1/2.
$$

Together with the [three- through ten-site theorem](../greentable/GreenTableRings.lean), this covers all periodic rings with $3\le N\le11$. The [twelve-site proof](../greendozen/README.md) extends this result. The [limit on the coefficient method](../rowslimit/README.md) shows that a proof for all sizes would need a different argument.

## Why this check is smaller

There are 1,024 words of odd occupation and $k=94$ proposed classes. Let $l(w)$ denote the label of a word and let $T_j w$ flip the two sites after $j$. A set bit denotes occupation. [Word decoding](GreenPackWords.lean) proves that the two exclusive-or operations implement these flips in the physical basis.

The [class test](GreenPackRoutes.lean) checks a representative for every class and examines every odd word. It applies both [row formulas](GreenPackAction.lean) to the single vector with entries $2^{16b}$ for $0\le b<k$. Each of the two answers must agree with that of the representative. Every component of the row difference has absolute value at most $2N^2<2^{16}$. So reducing the difference modulo $2^{16}$ and dividing repeatedly proves equality in **every column**, including the signs.

Next, take the same degree $m=2k$ [inverse certificate](../greenrows/README.md) as in the [smaller rings](../greentable/README.md). For a fixed degree $i$ and row $a$, store all columns in one integer

$$
 U_i(a)=\sum_{b=0}^{k-1} C_i(a,b)B^b,
 \qquad B=2^{1112}.
$$

The [generator](GreenPackGenerate.lean) works downwards from $P_m=1$ and $U_{m-1}=U_m=0$, proposing the scalar coefficients by the trace formula. Lean verifies the proposed data by kernel reduction.

* The [equation check](GreenPackEquation.lean) evaluates the two rows directly on $U_i$ and $U_{i-1}$. It requires $Z U_i + V U_{i-1} + U_{i-2}=P_i (B^a)_{0\le a<k}$. The [coefficient bounds](GreenPackLimits.lean) and the checked digit sizes make the absolute value of each residual coefficient less than $B$.
* The [product check](GreenPackProducts.lean) requires $P_{i+1}U_i(a)-P_i U_{i+1}(a)$ to be nonnegative, with each digit below $B/2$. The input coefficients are bounded by $2^{553}$. Since $2(2^{553})^2+B/2<B$, subtracting the checked digits from the formal products gives another bounded residual. Its vanishing proves all $1{,}661{,}168$ adjacent coefficient inequalities.
* [The soundness theorem](GreenPackTest.lean) constructs the required table. [The batch lemma](GreenPackBatch.lean) lets the kernel release working storage between consecutive intervals of degrees. All 189 degrees are covered.

## Reproduce

From the B28 directory with the pinned Lean toolchain,

```sh
nice -n 10 lake build Kitaev.PeriodicDoublet Kitaev.Cut.Transitions Kitaev.SpinEstimate
nice -n 10 lake env python3 -B extensions/greenpack/check.py
```

The [checker](check.py) builds prerequisites in a temporary directory, audits 52 statements and replays 177 declarations in 14 modules. There are no external data files. The eight batches took about seven minutes in the first run, with peak resident memory about 10.7 GiB.
