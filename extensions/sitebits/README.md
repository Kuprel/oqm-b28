# Strict local slopes through sixteen free bits

[Combined theorem](SiteBitsLarge.lean) · [Smaller sizes](SiteBitsSmall.lean) · [Implication for the bulk](SiteBitsResult.lean) · [Check](check.py) · [Kernel replay](records/replay.log)

For every cut on $n\le16$ free bits and every interior site $0<i<n$, Lean proves both statements below at every positive root $t$ of $\det D_n(t)=0$, with $u$ a positive unit kernel vector.

* The local contribution to the derivative satisfies $u^{\mathsf T}\gamma_i u>0$.
* The determinant of $D_n(t)+r L_i$ is nonzero **for every real $r>0$**, where $L_i$ is the [creation part](../tiltfield/TiltFieldDirection.lean) of $\gamma_i$.

These are 120 separate site checks. The earlier [root theorem](../cutseq/README.md) gives both uniqueness and positivity of the **sum** of all contributions. The new result establishes the sign at each interior site separately. [Theorem full](SiteBitsResult.lean) explains why extending the local result to an unbounded sequence of lengths would imply a single bulk transition. The unbounded case remains open.

## How the proof works

Use the [one-site certificate](../siteproof/README.md). One integer vector must satisfy the occupied-row sign condition and two inequalities at the endpoints of the cut enclosure. The [candidate generator](generate.py) searches in half the dimension and then reconstructs the full vector. The proof checks the full vector. No assumption about the search or its numerical accuracy enters the theorem.

For a vector $f$, let $T_{jk} f$ flip bit $k$ and multiply by the parity sign of the first $j$ bits. The [two-flip identity](SiteBitsEntry.lean) gives

$$
  2 L_i^{\mathsf T} f=T_{i,i}f+T_{i+1,i}f.
$$

This lets Lean check [the sign condition](SiteBitsTwins.lean) and [the two endpoint margins](SiteBitsGap.lean) using the [packed integer arithmetic](../cutbits/README.md). The lower bound charges the full uncertainty of the flipped coordinate even where the transposed field is zero. Thus a pass of the packed test suffices for the original inequalities.

## Reproduction

With the base Lean library built, Python 3.12, NumPy 2 and SciPy available, run at the repository root

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
nice -n 10 lake env python3 -B extensions/sitebits/check.py
~~~

The checker rebuilds the dependencies, regenerates the site vectors in a temporary directory, [audits](SiteBitsAudit.lean) all 151 statements and replays all 415 declarations in the seven new modules. The generated literals may vary between machines. The [reader](SiteBitsLoad.lean) supplies only candidate data. Lean checks the same inequalities on every run.
