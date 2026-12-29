# Zero density from 5000/10353 to 1/2

[Two-page note](depth.pdf) · [Typesetting source](depth.typ) · [Combined theorem](DepthBracket.lean) · [Lean audit](../../verification/lean438/Depth.log) · [Independent checks](../../verification/lean438/DepthExact.log) · [Kernel replay](../../verification/lean438/DepthReplay.log)

The [next extension](../lift/README.md) uses the four matrix certificates
below to improve the upper bound to $50000/103553$.

For the periodic supersymmetric Kitaev chain let $p$ be the first zero of the
ground energy density $e(\alpha)$ on $[0,1/2]$. We prove

$$
0.4601+2\cdot10^{-28}<p\le\frac{5000}{10353}=0.482951801410\ldots,
\qquad e(\alpha)=0\quad\left(\frac{5000}{10353}\le\alpha\le\frac12\right).
$$

The upper endpoint of the bracket moves down by $3250/5352501$ from
the [previous bound](../count/README.md) and by $21500/10673943$ from
the [submitted bound](../../checks/cut/lean/Zero.lean). The uniform gap result
still starts at $500/1031$.

## The all-length estimate

Put $\varepsilon=1/\alpha-2$. For the [signed charge](../../Kitaev/Cut/Cube.lean)
on $n$ free bits, [DepthInterval](DepthInterval.lean) proves

$$
D_n(\varepsilon)^2\succeq \frac1{16384} I
\quad\text{for every }n\ge0,\qquad
\frac{17}{250}\le\varepsilon\le\frac{353}{5000}.
$$

The [cubic criterion](../../Kitaev/Cut/Cubic.lean) requires only
$\varepsilon^3/16\le0.0000219934885<1/16384$. The interval meets
[the earlier result](../count/ReachInterval.lean) at $\alpha=250/517$.
Its other endpoint is $1/(2+353/5000)=5000/10353$.

## Recovering the change of norm

Take the 800 indicators of runs of twelve empty sites in one block. Let
$a,b$ be their vectors before and after a flip, $k=\sum_i a_i$,
$l=\sum_i b_i$ and $\Delta=\sum_i|a_i-b_i|$. We have $|k-l|\le\Delta\le13$.
Write $s_k,c_k$ for the sine and cosine of the decision angle at count $k$.
The cut weights are $s_k a/\sqrt{k}$ with the zero vector used at $k=0$.

For positive counts, expansion of the square gives

$$
\left\|\frac{s_k a}{\sqrt{k}}-\frac{s_l b}{\sqrt{l}}\right\|^2
=(s_k-s_l)^2+\frac{s_k s_l}{\sqrt{kl}}
\left(\Delta-(\sqrt{k}-\sqrt{l})^2\right).
$$

The parenthesis is nonnegative because $(\sqrt{k}-\sqrt{l})^2\le |k-l|$.
If either count vanishes the parenthesis is zero and the left side equals
$(s_k-s_l)^2$. The [normalization lemma](Normalization.lean) handles these
cases together. It retains the subtracted square when bounding the
coefficient by $Q_k Q_l$.

Set $y_k=k/800$, $X_k=x_0+\lambda\min(y_k,h)$ and
$\theta_k=2(\arctan X_k-\arctan x_0)$. The two envelopes are

$$
P_k=\frac{5\lambda}{3(1+X_k^2)},\qquad
Q_k=\sqrt{\mu}\frac{1-u_k^2}{1+u_k^2}.
$$

Here $u_k$ has denominator $2^{24}$ and lies in $[0,1]$. In addition to
the adjacent slope checks on $u$, the [row tests](normalized.py) verify

$$
s_k^2\le k Q_k^2,\qquad
\frac{11}{25}P_k^2(4k+13)\le 800^2 Q_k^2
\quad(0\le k\le800).
$$

The second test at zero matters even though the first is automatic there.
Since $(k-l)^2\le13(k+l)$, we have
$(\sqrt{k}+\sqrt{l})^4\le4(k+l)^2\le(4k+13)(4l+13)$.
Multiplying the second tests and taking square roots now gives

$$
\frac{11}{25}P_kP_l(y_k-y_l)^2\le Q_kQ_l(\sqrt{k}-\sqrt{l})^2.
$$

The [chord identity](../../Kitaev/Cut/Ramp0.lean) bounds
$(s_k-s_l)^2+(c_k-c_l)^2$ by $\frac{36}{25}P_kP_l(y_k-y_l)^2$.
The two estimates together bound the squared change of the cut weights
and cosine by $P_kP_l(y_k-y_l)^2+Q_kQ_l\Delta$. This reduces the squared
coefficient of the first envelope by $11/36$. Its squared Lipschitz bound
also improves from $2\lambda^2$ to $2\lambda^2/(1+x_0^2)^2$ by keeping
the denominator in the chord calculation.

## From matrix certificates to two tables

Four new files extend the energy certificates to 64 levels and the
noise certificates to as many as 79. They use the integer matrix format
of [Appendix A](../../checks/cut/README.md).

| Coupling $\varepsilon$ | Energy | Noise | Matrix tests |
| --- | --- | --- | ---: |
| $0.062$ | | [N062](../../checks/cut/N062.json.gz) | 122 |
| $0.066$ | [W066](../count/W066.json.gz) | | 368 |
| $0.070$ | [W070](W070.json.gz) | [N070](N070.json.gz) | 826 |
| $0.072$ | [W072](W072.json.gz) | [N072](N072.json.gz) | 796 |

To obtain the [lower interval](DepthANodes.lean), interpolate the energy
certificates at fraction $1/2$ and the noise certificates at fraction $3/4$
to reach $0.068$. For the [upper interval](DepthNodes.lean), interpolate
both pairs at fraction $3/10$ from $0.070$ toward $0.072$. Every
[intermediate certificate](DepthInterpolate.lean) includes the quadratic
mixing loss. Both intervals use the rational quadratic test of the
[count proof](../count/README.md) throughout. The matrices at $0.072$
alone give no zero-density claim there.

For a group of $m=2^j$ blocks there are only $m-1$ [internal gaps](InnerGaps.lean)
of 71 positions. The noise estimate for average content $y$ uses

$$
\kappa_j(y)=\frac{13}{(800m)^2}
\left(800m(\nu+\delta y)+71(m-1)(\nu+\delta)+c\right).
$$

The [initial table](RightGrid.lean) uses the exact count on the right as
well as the left. The shift $k/800\mapsto(k+1)/801$ stays in the same
one of 200 cells. Hence the interior row tests can use $801E/800$ in the
coefficient of the unoccupied fraction. A separate test keeps the original
$E$ on the left boundary. After each doubling we cap the table entries at
$78643$ in the integer encoding, so the decoded values are at most $0.1$.

At level 20 the table for contents $L,R$ lies above
$c_* - 4((0.3-L)_+^2+(R-0.3)_+^2)$. The [tail argument](../../Kitaev/Cut/Tail.lean)
controls all subsequent scales by a geometric series.

| Interval | Settings | Table data | $c_*$ | Tail cost | Remainder |
| --- | --- | --- | ---: | ---: | ---: |
| $[0.068,0.070]$ | [First](deptha.py) | [Tables](deptha.json.gz) | $200/2^{17}$ | $0.0003310$ | $305889/256000000$ |
| $[0.070,0.0706]$ | [Second](settings.py) | [Tables](depth.json.gz) | $54/2^{17}$ | $0.0003343$ | $397759/5120000000$ |

Both remainders exceed $1/16384$. For $n\le5$ the estimate is
$1-12\varepsilon$. The short-chain certificate handles $6\le n\le1000$.

## Finite roots and possible returns

Every positive root $r$ of $\det D_n$ satisfies

$$
r\ge\max\left(\frac{33}{500}+\sqrt{\frac9{1000(n+1)}},
               \frac{353}{5000}+\frac1{128\sqrt{n+1}}\right).
$$

The [exact cutoff](DepthInterval.lean) uses the first term for $n\le357$
and the second for $n\ge358$. [DepthWindow](DepthWindow.lean) applies
this to both the finite test and the clustering criterion for a single
transition. For any $\alpha\in[p,1/2]$, the [modulus estimate](../../Kitaev/Modulus.lean)
now gives $e(\alpha)<5597232027409/19064855664054818<0.00029359$.

## Reproduce the checks

From the B28 root the independent checks need only the Python standard library.

~~~sh
python3 -B extensions/depth/verify.py --jobs 2
python3 -B extensions/depth/rebuild.py
python3 -B extensions/depth/test_depth.py -v
~~~

[verify.py](verify.py) checks 2,112 matrix inequalities, both interpolations,
320,400 count and column pairs, all 40 doubling steps and both tails.
[rebuild.py](rebuild.py) reconstructs all 3,280,000 entries from the rational
settings. [test_depth.py](test_depth.py) exercises boundary cases and deliberate
corruptions. Numerical optimization is unnecessary for any check.

For Lean, first follow the [main build instructions](../../README.md#verify-the-proofs).
Use the pinned Lean 4.38.0-rc2 toolchain.

~~~sh
export LEAN_NUM_THREADS=1
lake env python3 -B extensions/count/check.py --jobs 3 --resume
lake env python3 -B extensions/depth/check.py --jobs 3 --resume
~~~

[check.py](check.py) writes the generated proofs to `.lake/depth`. It uses
the full count build and the original theorem objects. Allow about 17 GiB
for the largest single noise check. The optional second kernel pass
starts each module from its direct imports.

~~~sh
lake env bash -ec '
  export LEAN_PATH="$PWD/.lake/depth/out:$PWD/.lake/count/out:$PWD/.lake/theorem1/out:$LEAN_PATH"
  while read -r module; do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/depth/modules.txt
'
~~~

To typeset the note use Typst 0.15 with Lato and Libertinus Serif installed.

~~~sh
typst compile --pdf-standard 1.5 extensions/depth/depth.typ
~~~
