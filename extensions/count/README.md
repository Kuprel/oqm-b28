# Zero energy density down to 250/517

[Two-page note](count.pdf) · [Typesetting source](count.typ) · [Combined theorem](ReachBracket.lean) · [Lean audit](../../verification/lean438/Count.log)

The [next extension](../depth/README.md) reaches $5000/10353 < 0.482952$. The calculation below supplies its starting interval.

Let $p$ be the first zero of the ground energy density $e(\alpha)$ on $[0,1/2]$.
The result is

$$
0.4601 + 2\cdot10^{-28}<p\le\frac{250}{517}=0.483558994197\ldots <0.48356,
\qquad e(\alpha)=0\quad\left(\frac{250}{517}\le\alpha\le\frac12\right).
$$

The interval grows by $125/133386$ over the [earlier extension](../interval/README.md)
and by $750/533027$ over the [submitted bound](../../checks/cut/lean/Zero.lean).
The uniform spectral gap still starts at $500/1031$. Whether $p<0.47$ and
whether the zero set is connected remain open.

## Why the endpoint moves

Set $\varepsilon=1/\alpha-2$. The [signed charge](../../Kitaev/Cut/Cube.lean)
on $n$ free bits obeys $D_n(\varepsilon)^2\succeq\kappa I$ at every length,
with the two new estimates below.

| Range of $\varepsilon$ | $\kappa$ | Sufficient threshold at the upper end | Lean proof |
| --- | ---: | ---: | --- |
| $[31/500,33/500]$ | $9/1000$ | $\varepsilon^2/4=0.001089$ | [CountInterval](CountInterval.lean) |
| $[33/500,17/250]$ | $1/4096$ | $\varepsilon^3/16=0.000019652$ | [ReachInterval](ReachInterval.lean) |

The second bound is below $\varepsilon^2/4$ at $17/250$.
The [cubic criterion](../../Kitaev/Cut/Cubic.lean) supplies the needed sign
induction and a bounded trial energy at every size. Joining both intervals to
the submitted one gives the claimed density result since $1/(2+17/250)=250/517$.

## Keeping the count until the last rounding

Each block tests 800 starting positions for a run of twelve empty sites.
The tests can overlap. Each contributes either zero or one.
[CountGrid](CountGrid.lean) proves that the content is $y_k=k/800$
for an integer $0\le k\le800$. The 200-cell table is still used for doubling.
The first estimate now uses the same exact count for the decision, the energy
cost, and the noise bound. This removes the loss from taking separate worst
cases for quantities in the same cell.

Let $s$ be the decision function of Appendix B. For the second envelope take
$g(u)=((1-u^2)/(1+u^2),2u/(1+u^2))$. At each count we use a rational
$u_k\in[0,1]$ with denominator $2^{24}$. The [row tests](CountRows.lean)
check

$$
s(y_k)^2\le k\mu g_0(u_k)^2,\qquad
|u_{k+1}-u_k|\le L/800 \quad(k<800).
$$

The first inequality includes $k=800$. One can find the largest admissible
$u_k$ by binary search and enforce the adjacent bounds by lowering values in
two passes. The first inequality survives because $g_0$ is decreasing on $[0,1]$.

The extension $u(y)=\max(0,\min(1,\max_k(u_k-L|y-y_k|)))$ agrees at every sample
and is $L$-Lipschitz. The identity
$\|g(u)-g(v)\|^2=4(u-v)^2/((1+u^2)(1+v^2))$ gives the required variation bound
$4L^2|y-z|^2$ for the composite envelope. The proof only needs the first inequality at the attainable contents. [The generator](generate.py) specializes
the existing base lemma at exactly this point.

For the right cell $j$ take its upper endpoint $(j+1)/200$. For each $k$,
with $i=\min(\lfloor k/4\rfloor,199)$, the initial table must satisfy

$$
G V_0(i,j)\le
s(y_k)^2\left(E\frac{199-j}{200}-w_2-d\left(800-\frac{k+1}{2}\right)\right)-\ell_k .
$$

Here $G$ is positive and $\ell_k$ is the localization cost. Their rational
formulas are `Spec.factor` and `Spec.loss` in [CountRows](CountRows.lean).
After division by $G$, round the intercept down and the magnitude of the
slope up at precision $2^{-40}$. The minimum over counts in a cell is
then rounded down to precision $2^{-17}$. Row 199 includes counts 796
through 800. Lean verifies all $801\cdot200$ comparisons for each first
table. The two exterior corners and the left boundary have separate tests.

## From local bounds to all lengths

The matrix format and bond inequalities are those of
[Appendix A](../../checks/cut/README.md). The first two columns below link
to the data for energy and localization noise.

| Energy | Noise | $\varepsilon$ | Matrix inequalities |
| --- | --- | ---: | ---: |
| [W062](../../checks/cut/W062.json.gz) | [N062](../../checks/cut/N062.json.gz) | $31/500$ | $368+122$ |
| [W066](W066.json.gz) | [N066](N066.json.gz) | $33/500$ | $368+119$ |
| [W068](W068.json.gz) | [N068](N068.json.gz) | $17/250$ | $368+119$ |

Numerical optimization suggested the integer matrices and the table
parameters. The proof uses only their final values. Each pair has a common
energy profile $(E,d,w_1,w_2)$ chosen to cover both endpoints, including
the quadratic cost of mixing. The [first](CountNodes.lean) and
[second](ReachNodes.lean) pairs each certify a continuum. If $A,B$ are
the endpoint margins, covering $Lt(1-t)$ by $(1-t)A+tB$ for $0\le t\le1$
requires $A,B\ge0$ and either $L\le A+B$ or $(L-A-B)^2\le4AB$.

For $n\le5$ use $1-12\varepsilon$. The short-chain certificate handles
$6\le n\le1000$. For larger $n$ the table bound is propagated by doubling.
At the last level the analytic tail costs at most four times the first
loss because the losses decrease geometrically with ratio at most $3/4$.

| Parameters | Tables | Doublings | Final fit | Total tail cost | Remaining bound |
| --- | --- | ---: | ---: | ---: | ---: |
| [First interval](settings.py) | [data](tables.json.gz) | 14 | $1534/2^{17}$ | $1/375$ | $222089/24576000$ |
| [Second interval](reach.py) | [data](reach.json.gz) | 20 | $80/2^{17}$ | $1/2850$ | $3029/11673600$ |

## Finite roots and a possible return to positive density

Every positive root $r$ of $\det D_n$ satisfies

$$
r\ \ge\ \max\left\{
\frac{33}{500}+\sqrt{\frac{9}{1000(n+1)}},\
\frac{17}{250}+\frac{1}{64\sqrt{n+1}}
\right\}.
$$

The [first term is larger](ReachInterval.lean) for $n\le1568$. The second
is larger thereafter. [ReachWindow](ReachWindow.lean) uses both terms in the
finite test and in the equivalent clustering criterion for a single transition.
The [modulus estimate](../../Kitaev/Modulus.lean) with the zero at $250/517$
gives the following bound on any return after $p$.

$$
e(\alpha)< \frac{14709566089}{47603759132178}<0.000309001
\qquad (p\le\alpha\le1/2).
$$

## Reproduce the checks

Run the independent tests from the repository root using the Python standard library.

```sh
python3 -B extensions/count/verify.py --jobs 4
python3 -B extensions/count/rebuild.py
python3 -B extensions/count/test_count.py -v
```

[verify.py](verify.py) evaluates the rational formula for every count and
column directly, bypassing the stored intercepts and slopes. It reuses the
independent matrix and doubling checkers. [rebuild.py](rebuild.py) separately
reconstructs the 2,800,000 entries and the integer rounding data.
[test_count.py](test_count.py) includes an altered profile valid at both
endpoints that fails inside the interval.

For Lean, follow the [main build instructions](../../README.md#verify-the-proofs)
and then run the additional proof.

```sh
export LEAN_NUM_THREADS=1
lake env python3 -B extensions/count/check.py --jobs 4 --resume
```

[check.py](check.py) generates proofs under `.lake/count`. It reuses the
main certificate objects under `.lake/theorem1/out`. No earlier extension
build is needed. A single worker can use 16 GiB for the largest noise check.
`--upper-only` skips the final combination with the spin bound.
`--first-only` checks just the interval through $33/500$.

The independent kernel replay uses each module's direct imports.

```sh
lake env bash -ec '
  export LEAN_PATH="$PWD/.lake/count/out:$PWD/.lake/theorem1/out:$LEAN_PATH"
  while read -r module; do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/count/modules.txt
'
```

To typeset the note, use Typst 0.15 with Lato and Libertinus Serif installed.

```sh
typst compile --pdf-standard 1.5 extensions/count/count.typ
```
