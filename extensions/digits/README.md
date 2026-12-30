# Six sites, with every product length checked in Lean

[DigitFinish](DigitFinish.lean) proves **every_word5** for the [two-matrix criterion](../words/README.md). With five free bits, let $\delta$ be the vacuum and let $A,B,G$ be the integer matrices defined from the charge. Then

$$
(U\delta)^\top G(V\delta)\ge0
$$

for every two finite words $U,V$ in $A,B$. Either word may be empty. [One and two free bits](../words/ProductExamples.lean) and [three and four free bits](../rays/README.md) have smaller proofs.

The proof checks the [six-site cone](../six/README.md) in the Lean kernel, independently of the Python calculation. It verifies the vacuum, all 1,586 image representations and all 628,849 ordered pairings. The 793 vectors have 32 coordinates each. There is no conclusion yet for arbitrarily many sites.

## Checking a vector equality with one integer

For a vector $v$ in recursive cube order, set

$$
C(v)=\sum_{j=0}^{31}v_j\, 2^{448j}.
$$

[DigitCode](DigitCode.lean) proves that $C(v)=0$ implies $v=0$ when every $|v_j|<2^{448}$. Split the vector into halves. The code of the first half is divisible by the scale of the second, and its absolute value is strictly smaller than that scale. It therefore vanishes. The second code vanishes as well. Repeat on each half.

For a claimed identity $q A r_i=\sum_j a_j r_j$, Lean checks that $0<q\le2^{360}$ and the natural coefficients sum to at most $2^{360}$. Matrix entries have absolute value at most 64 and generator coordinates at most $2^{50}$. [DigitBounds](DigitBounds.lean) proves these bounds suffice for the difference to fit. [DigitBlend](DigitBlend.lean) checks the scalar identity, using the transpose of $A$ on the vector of place values. The same test applies to $B$.

## Checking a row of pairings

For each coordinate $k$, [DigitData](DigitData.lean) stores an integer with fields $r_{j,k}+2^{50}$ of width 128 bits. [DigitPack](DigitPack.lean) and [DigitSign](DigitSign.lean) prove the extraction and sign rules. After removing the offsets and applying $G$, [DigitGram](DigitGram.lean) gives, for each $i$, the packed integer

$$
\sum_{j=0}^{792} (r_i^\top G r_j)\,2^{128j}.
$$

Each pairing has absolute value at most $2^{116}$. Adding $2^{127}$ in every position produces valid unsigned fields, with the high bit set exactly where the pairing is nonnegative. One mask checks all 793 signs. Lean verifies the three precomputed vectors against the matrices defined by the charge.

[DigitCheck](DigitCheck.lean) combines the tests. [DigitStart](DigitStart.lean) specializes them to six sites. Eight batches cover the disjoint row intervals starting at $0,100,\ldots,700$ and ending before 793. [ProductClosure](../words/ProductClosure.lean) then proves the assertion for all word lengths by induction and bilinearity.

## Reproduction

From the repository root, with the project toolchain and dependencies available, run

~~~sh
nice -n 10 python3 -B extensions/digits/check.py
~~~

The [kernel replay](records/replay.log) checked 337 declaration types across 33 modules, with no skipped entries. The [axiom audit](records/axioms.txt) covers all 62 explicit theorems in this extension.

An optional [data comparison](compare.py) reads the literal fields and the [JSON file](../six/six.json). Each weight field has a ten-bit index and a 342-bit coefficient. This comparison is independent of the Lean proof and is unnecessary to run the proof.

~~~sh
nice -n 10 python3 -B extensions/digits/compare.py
~~~
