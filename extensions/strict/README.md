# A second calculation at the same coupling

The [Lean proof](../below/README.md) and this numerical proof both use [the 635-state starting series](series.npz). They use different pairs of radii and different models for the derivative. This calculation checks numerical inequalities outside Lean. The Lean proof verifies its own inequalities from the supplied witnesses.

[Proof (12 pages)](strict.pdf) · [Typst source](strict.typ) · [Verifier](verify.py) · [Run log](verification.log) · [Regression logs](regression.log)

The periodic supersymmetric Kitaev chain has zero ground energy density at $\alpha=50000/106383$. In particular its first zero $p$ satisfies

$$
p\le\frac{50000}{106383}=\frac{47}{100}-\frac{1}{10638300}<0.47.
$$

This proves the quantitative target of [B28](https://openquantumproblems.com/p/B28). The argument allows more than one transition.

## All chain lengths

The [renewal construction](../renewal/renewal.pdf) uses one series of coefficients for the trial states at **every** length. A solution of its equation bounds the total trial energy independently of the number of sites. Dividing by the length gives zero limiting energy density. The periodic ground energy at finite length can still be strictly positive.

For the separate cut problem, put $\varepsilon=1/\alpha-2=6383/50000$ and $N=n+1$. For every $N\ge1$, including 503, the cut matrix $D_n(\varepsilon)$ is nonsingular, its signed ground eigenvalue is negative, and its largest positive determinant root exceeds $\varepsilon$. These implications of zero density follow from [the sign criterion](../../Kitaev/Cut/Criterion.lean) and [the extreme-root theorems](../../Kitaev/Cut/Extremes.lean). The [finite Lean proof](../nine/README.md) also controls the **smallest** positive root through 2,662 sites.

## How the proof works

The proof uses the [shift estimate](../refined/refined.pdf) and the [finite-rank correction](../corrected/corrected.pdf). The main series has 635 states. Its residual at the larger radius is below $7.644\cdot10^{-9}$. To pass from this approximation to an exact solution, we use three estimates.

* A multiplier built from both ends of a word controls the derivative at two auxiliary series. Two parity tests at each radius suffice. The largest matrix has order 71,289.
* A pair of quadratic inequalities on a binary tree controls the difference between derivatives at the auxiliary and main series. The inverse bounds in the last column apply at the main series.
* Only certain splits of a word have the required parity on both sides. Counting these splits together with the runs of adjacent zeros gives convergence of the Newton iteration.

| Radius | Auxiliary states | Left change | Right change | Inverse bound |
| ---: | ---: | ---: | ---: | ---: |
| 1.0125 | 45 | 0.00070 | 0.00075 | 700 |
| 1.01325 | 40 | 0.001095 | 0.00115 | 350 |

## Reproduce the checks

Keep this directory next to [corrected](../corrected/) and [renewal](../renewal/). The recorded environment used Python 3.12.3, NumPy 2.5.4, SciPy 1.18.1 and python-flint 0.9.0 on Linux x86-64. Use IEEE binary64 round-to-nearest and a C11 compiler named `cc` with AVX2 and FMA support. From the B28 root run

~~~sh
nice -n 19 python3 -B extensions/strict/verify.py
~~~

The three parts can also be run separately. All three are required with identical code and data. The recorded run used three workers for the blocked products and one thread per BLAS operation. The worker count can be set with B28_WORKERS between 1 and 16. Use the sequential commands below to limit peak memory to one part at a time.

~~~sh
nice -n 19 python3 -B extensions/strict/verify.py --only lower
nice -n 19 python3 -B extensions/strict/verify.py --only upper
nice -n 19 python3 -B extensions/strict/verify.py --only series
~~~

| Part | Inputs | Wall time | Peak resident memory |
| --- | --- | ---: | ---: |
| Lower radius | [lower.npz](lower.npz) | 6,392 s | 48.30 GiB |
| Upper radius | [upper.npz](upper.npz) | 5,292 s | 44.55 GiB |
| Starting series | Both above and [series.npz](series.npz) | 669 s | 1.04 GiB |

Two optional checks use much less memory. The first tests the word identities and both matrix kernels. The second compares the assembled forms with a direct sum over output words on 40 inputs, using ordinary binary64 arithmetic. Its largest discrepancy was below $4.6\cdot 10^{-11}$. The proof uses the enclosed inequalities in the main verifier.

~~~sh
nice -n 19 python3 -B extensions/strict/check_small.py
nice -n 19 python3 -B extensions/strict/check_pairing.py
~~~

## Audit guide

[points.py](points.py) and [modes.py](modes.py) specify the two ends. The [symbol construction](../corrected/edges.py), [crossing terms](../corrected/boundary.py) and [tree inequalities](../corrected/gain.py) appear in the [finite-rank method](../corrected/corrected.pdf).

[matrix.py](matrix.py) retains the original upper triangle and diagonal and writes a candidate factor into the lower triangle. [gram.c](gram.c) checks its product independently. The proof uses explicit error bounds on both assembly and the Gram product. Cholesky success alone would be insufficient. [check_pairing.py](check_pairing.py) contracts the output series directly for comparison. [check_small.py](check_small.py) exercises boundary sizes, perturbs the reference entries and proposed factors, and checks 8,128 word and multiplier pairs at each radius.

[residual.py](../renewal/residual.py) checks stability, normalization and the equation error in ball arithmetic. [bounds.py](bounds.py) verifies the scalar estimates with rational arithmetic, including the infinite tail of each run and the convergence of the Newton iteration.
