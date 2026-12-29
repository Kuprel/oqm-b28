# Zero density from 125/258 to 1/2

The [later count proof](../count/README.md) extends this interval to $[250/517,1/2]$. The argument below is independently reproducible.

[Two-page research note](interval.pdf) · [Typesetting source](interval.typ) · [Lean audit](../../verification/lean438/Interval.log)

Let $p$ be the first zero of the ground energy density $e(\alpha)$ on $[0,1/2]$.
The [combined Lean theorem](Bracket.lean) proves

$$
0.4601+2\cdot10^{-28}<p\le \frac{125}{258}=0.484496124\ldots <0.4845,
\qquad e(\alpha)=0\quad(125/258\le\alpha\le1/2).
$$

The [submitted proof](../../checks/cut/lean/Zero.lean) starts at $500/1031$.
The added interval has width $125/(258\cdot1031)$.
The proven uniform gap still starts at $500/1031$.


## How the endpoint changes

Write $\varepsilon=1/\alpha-2$. The [new square bound](Interval.lean) is

$$
D_n(\varepsilon)^2 \succeq \frac{1827}{409600} I
\quad\text{for every } n\ge0,\quad 31/500\le\varepsilon\le 8/125.
$$

Here $n$ counts the free bits of the [signed charge](../../Kitaev/Cut/Cube.lean).
At the upper endpoint $\varepsilon^2/4=0.001024$, just above the old
guarantee of $0.001$. The new bound is $0.00446044921875$.
Thus [Theorem A](../../Kitaev/Cut/Link.lean) applies directly. Substitution
gives $1/(2+8/125)=125/258$. Joining this with the old result includes
the solvable endpoint $\alpha=1/2$.

### Local inequalities and interpolation

The matrices use the same word states, block size and integer format as
[Appendix A](../../checks/cut/README.md). The untrusted numerical search
optimized the margins against the previous endpoint, with 40 energy levels
and 39 noise levels before folding the first noise level into the window.
For the energy certificate the right end was solved separately. After rounding,
the end constant was adjusted to cover the last block. All matrix tests and
all interpolation margins were checked again with the final values.

| Parameter | Energy matrices | Noise matrices |
| --- | ---: | ---: |
| $8/125$ | [368](W064.json.gz) | [119](N064.json.gz) |
| $31/500$ | [368](../../checks/cut/W062.json.gz) | [122](../../checks/cut/N062.json.gz) |

[WideNodes.lean](WideNodes.lean) interpolates each pair over the full
interval of width $1/500$. For each margin the proof checks
$L t(1-t)\le (1-t)A+tB$ on $[0,1]$, with the appropriate loss $L$ and
endpoint margins $A,B$. It uses the constants of the new endpoint throughout.
For $6\le n\le1000$ the short-chain margin already includes $1827/409600$.
For $n\le5$, the direct estimate $1-2(n+1)\varepsilon$ is at least $29/125$.

### Tables and the infinite tail

The base step uses the decision function of Appendix B. Its factor $G$
multiplies a signed lower bound. Rounding uses the upper approximation for
positive entries and the lower approximation for negative entries. Lean proves

$$
1262406807358/2^{40}\le G\le1262406807359/2^{40}.
$$

The lower approximation improves on the former choice $1$. This matters
when a negative entry contributes to a later average.

The [integer tables](tables.json.gz) have 200 cells per axis. We chose new
centers and widths for twelve doubling steps. There are thirteen tables $V_j$
and twelve intermediate tables $W_j$. One integer $x$ represents the value
$(x-65536)/131072$. Each step uses the two decisions from Appendix B and
checks every triple of cells, including both possible rounded averages.

At level 12, for $\phi(x)=\max(x,0)^2$, the final table dominates

$$
\frac{1240}{131072}-4\bigl(\phi(3/10-L)+\phi(R-3/10)\bigr).
$$

With squared width $1/1040$ the [tail estimate](../../Kitaev/Cut/Top.lean)
costs at most $1/800$ initially. Subsequent losses decrease by a factor
of at most $3/4$. The total loss is at most $1/200$, leaving exactly
$1240/131072-1/200=1827/409600$. The same tree argument works at every
length above 1,000 bits.

## Consequences for the open questions

Let $a$ and $b$ be the limits of the smallest and largest positive roots of
$\det D_n(\varepsilon)$, respectively. The [root formulas](../roots/README.md)
and the new bound give $8/125\le a\le b<798/4601$ and $p=1/(2+b)$.

There is also a finite-size improvement. For positive $x,y$ the
[charge difference](RootDistance.lean) satisfies

$$
\|(D_n(x)-D_n(y))v\|^2=(n+1)(x-y)^2\|v\|^2 .
$$

In the block recursion the two diagonal differences have opposite signs
and the off-diagonal differences are $(x-y)I$. Symmetry cancels the cross terms.
Take $x=8/125$ and a nonzero vector in the kernel at a positive root $y$.
The square bound and the exclusion of roots through $x$ give

$$
 y \ge d_n := \frac{8}{125}+
      \sqrt{\frac{1827}{409600(n+1)}}.
$$

The [finite test](WindowTest.lean) therefore needs only pairs of roots in
$[d_n,798/4601)$. For example, if all such pairs have separation less than
$(4-2\sqrt3)/\sqrt{n+1}$ at a single $n\ge1$, then
$(n+1)e(\alpha)<2\alpha^2$ for every $\alpha\in[p,1/2]$.
A single transition is equivalent to finding arbitrarily large sizes
with arbitrarily small pairwise separations in this window.

Without any hypothesis about finite roots, the [two-zero estimate](../../Kitaev/Modulus.lean)
applied to $p$ and $125/258$ gives, throughout $[p,1/2]$,

$$
e(\alpha)<\frac12\left(\frac{125/258-0.4601}{125/258+0.4601}\right)^2
=\frac{990423841}{2969625847682}<0.000333519.
$$

## Reproduce the checks

Run the commands from the repository root. The first three use the Python
standard library. [verify.py](verify.py) reconstructs the 977 matrices and
checks interpolation, the tables and the infinite tail with the original
[exact checker](../../checks/cut/verify.py). [rebuild.py](rebuild.py)
reconstructs all table integers from the two new matrix files and the twelve
choices of centers and widths. The negative tests alter data in memory.

```sh
python3 -B extensions/interval/verify.py --jobs 4
python3 -B extensions/interval/rebuild.py
python3 -B -m unittest -v extensions.interval.test_interval
```

For Lean, first follow the [project setup](../../README.md#verify-the-proofs).
With the full `checks/theorem1.py` run already available, only the last command
below is needed. With just its `--only upper` run, add `--upper-only` to the
last command. That skips only [Bracket.lean](Bracket.lean), which uses the spin
lower bound.

```sh
export LEAN_NUM_THREADS=1
lake build
lake env python3 -B checks/theorem1.py --jobs 4 --resume
lake env python3 -B extensions/interval/check.py --jobs 4 --resume
```

[check.py](check.py) generates the matrix and table proofs in `.lake/interval`.
It specializes the original `Held`, `Range`, `BaseTab`, `Top` and `Final`
lemmas in a separate namespace. Lean checks the generated sources and
[ProofAudit](../../checks/ProofAudit.lean) rejects dependencies outside the
three standard axioms. The full run comprises 172 modules. A single process
can use 16 GiB during the largest noise matrix check.

To replay every extension module in a separate kernel environment with
its direct imports, run

```sh
lake env bash -ec '
  export LEAN_PATH="$PWD/.lake/interval/out:$PWD/.lake/theorem1/out:$LEAN_PATH"
  while read -r module; do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/interval/modules.txt
'
```

The two-page note can be built using Typst 0.15 with the Lato font.

```sh
typst compile --pdf-standard 1.5 extensions/interval/interval.typ
```

The [verification records](../../verification/README.md) distinguish this
extension from the original certificate run and the submitted manuscript.
