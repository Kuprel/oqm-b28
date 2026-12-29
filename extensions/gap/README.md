# Explicit gap bounds for shorter rings

For every coupling $500/1031\le\alpha\le1/2$, the spectral gap is at least
**0.0006 for every ring with 150,000 or more sites**. At one billion
sites the bound increases to **0.000754**. Theorem 5 of the submitted
[paper](../../paper/gap.tex) gives 0.0006 starting at one billion sites.
The improvement uses the same certificate data.

[Lean theorem](../../checks/gap/lean/SharpGap.lean) · [Axiom audit](../../verification/lean438/SharpGap.log) · [Endpoint tests](../../Kitaev/Gap/FiniteWindow.lean)

| Minimum number of sites | Gap lower bound |
|---:|---:|
| 50,000 | 0.00037 |
| 100,000 | 0.00054 |
| 150,000 | 0.00060 |
| 300,000 | 0.00065 |
| 1,000,000 | 0.00070 |
| 10,000,000 | 0.00074 |
| 100,000,000 | 0.00075 |
| 1,000,000,000 | 0.000754 |

For $N\ge10^8$ and $500/1031\le\alpha<1/2$, Theorem 8 with the
seventh row gives the explicit energy bound

$$
E_N(\alpha)\le130 N^2\,2^{-\lfloor(N-3)/2\rfloor/9601}.
$$

The submitted explicit exponent has denominator 12001 and applies from
$10^9$ sites. The new estimates concern the gap and the energy inside the
established restoration interval. The location of its lower endpoint is
a separate question.

## The improvement in the transfer estimate

Use the notation of the paper. Let $v$ be an odd unit eigenvector of
$H_N=Q_N^2/2$ with positive energy $L\le0.0008$, and put
$\lambda=2L/\alpha^2\le8.504L\le0.006804$.
Let $A_i$ be the indicator of sixteen empty sites starting at $i$,
$n=\sum_i A_i$, and $D(X)=[n,[n,X]]$. For $N\ge50000$ we prove

$$
\|[Q_N,n]v\|^2\le0.54 N.
$$

The paper used $3\cdot16^2N=768N$. The following bounds control the two
terms of the exact identity

$$
\|[Q_N,n]v\|^2=
\operatorname{Re}\langle Q_Nv,D(Q_N)v\rangle-
\langle v,D(H_N)v\rangle.
$$

**Single flips.** When the site before a flip is occupied, only a run
starting at the flipped site can change. Otherwise the absolute value
of the coefficient is $1-2\alpha\le31/1031$. In either case the
coefficient times the squared change in $n$ is at most 8.
The weighted inequality $2xy\le25x^2+y^2/25$ and the identity
$\|Q_N v\|^2=2L$ give

$$
|\operatorname{Re}\langle Q_Nv,D(Q_N)v\rangle|
\le 8N(25\cdot2L+1/25)/2\le0.32N .
$$

[RunCost.lean](../../Kitaev/Gap/RunCost.lean) also proves a bound of
$4.6N$ for the full commutator using the two flip coefficients alone.

**Neighboring pairs.** A pair flip changes at most seventeen run
indicators. Thus $(\Delta n)^2\le17\sum_i|\Delta A_i|$. After taking
absolute values, the Hamiltonian coefficient is $\alpha^2$ times the
coefficient in the ring localization cost $\mathcal N$. Consequently

$$
|\langle v,D(H_N)v\rangle|\le (17/4)\mathcal N(|v|).
$$

The real matrix of $2H_N/\alpha^2$ in the signed odd-sector basis has
nonpositive off-diagonal entries. Taking absolute values costs no energy.
The original bound on runs gives
$(G-\lambda)\langle n\rangle_v\le\nu N+70\lambda$, where
$G\ge0.0234$ and $3\nu\le G-0.0003$. These inequalities imply
$\langle n\rangle_v\le N/2$.

We interpolate the same five noise certificates a second time. This
gives uniform coefficients $0.01,0.083$ in the localization estimate.
Combining the bounds gives

$$
\mathcal N(|v|)\le70\lambda+0.01N+0.083\langle n\rangle_v
\le70\cdot0.006804+0.0515N .
$$

Together the two contributions are below $0.54N$ at $N\ge50000$.
[RunNoise.lean](../../Kitaev/Gap/RunNoise.lean) proves the bound for complex
eigenvectors without requiring unit normalization.

## Excluding a whole energy interval

Keeping the different endpoint constants in the count interpolation
raises $0.9$ to $0.9078$. The spectral inequality from the paper becomes

$$
(G-\lambda)\vartheta\le 2(\nu+70\lambda/N),\qquad
\vartheta=0.9078-40\lambda/N-\sqrt{0.54/(2LN)} .
$$

Fix $N\ge M\ge50000$. For $0<a<b\le0.0008$, choose rational bounds
$u,v$ for the square-root loss at $a,b$ for $N=M$.
The linear interpolant $R(L)$ between them bounds the loss from above,
since $L^{-1/2}$ is convex. Lean proves this inequality by multiplication
using $v\le u$ and $au\le bv$.
On $[a,b]$ we have $\vartheta\ge0.90779-R(L)$.

If $0.90779-u\ge2/3$, the spectral inequality and the bounds on
$G,\nu$ force

$$
(0.0234-8.504L)(0.90779-R(L))\le0.0154+1/M .
$$

The factors on the left are affine with opposite slopes, so the
product is concave. A strict reverse inequality at both endpoints
excludes every eigenvalue in the interval. The continuity argument
starting from $\alpha=1/2$ puts the ground doublet below this interval
and all other levels above it, giving a gap of at least $b-a$.

For example, the third row uses $M=150000$, $a=0.000031$,
$b=0.000631$, $u=0.240966$, and $v=0.05341$.
The [eight exact tests](../../Kitaev/Gap/FiniteWindow.lean) use only
rational arithmetic.

## Reproduce the checks

Run the following commands from the B28 root with the pinned Lean
and Mathlib toolchains. The gap check is independent of the large spin
witnesses used for the lower bound on the critical coupling.

```sh
lake build Kitaev.Cut.Tab Kitaev.Gap.Final Kitaev.Gap.NData Kitaev.Gap.Nodes \
  Kitaev.Gap.FiniteWindow Kitaev.Gap.RawI Kitaev.Gap.RawR Kitaev.Exponential
lake env python3 -B checks/theorem1.py --only gap --jobs 3
```

The file `.lake/theorem1/SharpGap.log` reports the two theorem statements
and all their axioms. The submitted paper and its original verification
records remain separate.
