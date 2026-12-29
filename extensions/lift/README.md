# Zero density from 50000/103553 to 1/2

[Two-page note](lift.pdf) · [Typst source](lift.typ) · [Combined theorem](LiftBracket.lean) · [Lean audit](../../verification/lean438/Lift.log) · [Independent checks](../../verification/lean438/LiftExact.log) · [Kernel replay](../../verification/lean438/LiftReplay.log)

For the periodic supersymmetric Kitaev chain, let $p$ be the first zero of
the limiting energy density $e(\alpha)$ on $[0,1/2]$. We prove

$$
0.4601+2\cdot10^{-28}<p\le\frac{50000}{103553}=0.482844533717\ldots,
\qquad e(\alpha)=0\quad\left(\frac{50000}{103553}\le\alpha\le\frac12\right).
$$

This lowers the [previous upper bound](../depth/README.md) by
$115000/1072084209$ and the [submitted bound](../../checks/cut/lean/Zero.lean)
by $226500/106763143$. The uniform ring gap result still starts at $500/1031$.

At $\alpha=0.47$ we also [exclude positive determinant roots](LiftFinite.lean)
up to $\varepsilon=6/47$ through 148 sites. The [next finite estimate](../finite/README.md)
extends this to 512 sites and proves the cubic inequality through 502 sites.


## A unit vector for each cut count

Set $\varepsilon=1/\alpha-2$. We use the [signed charge](../../Kitaev/Cut/Cube.lean)
$D_n(\varepsilon)$ on $n$ free bits. Let $H$ denote the quadratic form of
its square. Each block has 800 possible starts for a run of twelve empty
sites. Before and after one flip write $a,b$ for the indicator vectors,
$k=\sum a_i$, $l=\sum b_i$ and $\Delta=\sum |a_i-b_i|$. Then
$|k-l|\le\Delta\le13$ and $2a\cdot b=k+l-\Delta$.

The new [weights](LiftBase.lean) use one coordinate for the energy term
in the noise estimate. Put $C=419068087026104/2^{44}$ and set

$$
w(a)=(r_k,\sqrt C\,g_k,u_k a),\qquad r_k=\sqrt{1-Cg_k^2-ku_k^2}.
$$

The [data](settings.py) give $u_k,g_k,R_k$ as multiples of $2^{-40}$.
Here $R_k$ is a lower bound for $r_k$. At each of the 801 counts we check
$0\le u_k\le g_k$, $R_k\ge0$ and $R_k^2+Cg_k^2+ku_k^2\le1$.
For the 10,322 pairs $0\le k<l\le800$ with $l-k\le13$ we check

$$
2\le2(R_k R_l+Cg_k g_l+k u_k u_l)+(l-k)g_k g_l .
$$

To see why these tests suffice, suppose $k\le l$. Expand the square to get

$$
\|w(a)-w(b)\|^2-g_k g_l\Delta
=2-2(r_k r_l+Cg_k g_l)-(k+l)u_k u_l
  +\Delta(u_k u_l-g_k g_l).
$$

The right side is largest at $\Delta=l-k$. At that point it is nonpositive
by the pair test when $k<l$ and is zero by normalization when $k=l$.
This covers flips from zero hits as well.

## Cancellation in the energy

Write $N_f$ for the off-diagonal correction with weight $f$ in the
[splitting identity](../../Kitaev/Cut/Local.lean). For a nonnegative vector
$\psi$, write $g\psi$ for pointwise multiplication by $g_{k(x)}$.
The nonpositive off-diagonal entries and the distance estimate give

$$
\sum_j H(w_j\psi)
=H(\psi)+N_{\|w(a)-w(b)\|^2}(\psi)
\le H(\psi)+N_\Delta(g\psi)
\le H(\psi)+\sum_x \kappa(k(x))g_{k(x)}^2\psi(x)^2+C H(g\psi).
$$

Here $\kappa(k)=800\nu+\delta k+c$, with $c=10\nu+2c_{12}$ and
$(\nu,\delta,c_{12})$ given by `NOISE` in [settings.py](settings.py).
The second coordinate contributes exactly $C H(g\psi)$ on the left.
[Cancel it](LiftCut.lean) and use $H(r\psi)\ge0$. The $k$ available
positions have sum at least $k(k+1)/2$ when numbered from 1. Thus the
[bound per configuration](LiftPairs.lean) for right content $y$ is

$$
k u_k^2\left(E(1-y)-w_2-d\left(800-\frac{k+1}{2}\right)\right)
 -(800\nu+\delta k+c)g_k^2.
$$

The pair tests already account for the variation of $g$. No separate
Lipschitz estimate for it enters this bound.

## A uniform estimate at every length

[Interpolation](LiftNodes.lean) uses the energy and noise certificates
[W070](../depth/W070.json.gz), [W072](../depth/W072.json.gz),
[N070](../depth/N070.json.gz) and [N072](../depth/N072.json.gz).
Taking fractions $3/10$ and $53/100$ of the interval $[0.070,0.072]$
gives the endpoints $0.0706$ and $0.07106$. Both steps of interpolation
include the quadratic correction. The independent verifier checks
1,622 matrix inequalities.

The [row tests](LiftRows.lean) compare the bound above with the first
table at all 801 counts and 200 right cells. For a real block on the
left, the greatest possible right content in column $j<199$ is
$(4j+3)/800$, and in column 199 it is 1. The [right grid](../depth/RightGrid.lean)
implements this using the factor $801/800$. A virtual block on the left
has its own boundary test.

The [tables](lift.json.gz) use the [doubling proof](../depth/README.md#from-matrix-certificates-to-two-tables)
with 71 positions between blocks. After 20 doublings, the bound for
contents $L,R$ lies above $58/2^{17}-4((0.3-L)_+^2+(R-0.3)_+^2)$.
The [infinite tail](../../Kitaev/Cut/Tail.lean) costs at most $421/1250000$.
The long-chain remainder is

$$
\frac{58}{131072}-\frac{421}{1250000}
=\frac{541209}{5120000000}>\frac1{16384}.
$$

The short-chain bounds cover $n\le1000$. [LiftInterval](LiftInterval.lean)
therefore proves

$$
D_n(\varepsilon)^2\succeq\frac1{16384} I\quad(n\ge0),\qquad
\frac{353}{5000}\le\varepsilon\le\frac{3553}{50000}.
$$

Throughout the interval $\varepsilon^3/16\le0.0000224261966885<1/16384$.
The [cubic criterion](../../Kitaev/Cut/Cubic.lean) proves zero density
and the previous result covers the rest of the interval to $1/2$.
The [modulus bound](../../Kitaev/Modulus.lean) gives
$e(\alpha)<554727180706609/1906898866361413218<0.00029091$
on $[p,1/2]$.

## What the finite check at 0.47 proves

Put $N=n+1$, $a=9/125$, $h=247781/524288$ and $d=1643843699/2^{44}$.
For $n\ge6$ the hard right boundary of [W072](../depth/W072.json.gz)
gives $D_n(a)^2\succeq(h-d(n-6))I$. At a positive determinant root $t$,
apply this to a kernel vector and use
$(D_n(t)-D_n(a))^2=N(t-a)^2I$. It follows that

$$
h+7d\le N\big((t-a)^2+d\big).
$$

Every positive root exceeds $353/5000$ by the previous result. For
$b\ge367/5000$ a root $t\le b$ would satisfy $|t-a|\le b-a$.
Thus $N((b-a)^2+d)<h+7d$ excludes all such roots.
[Monotonicity](../../Kitaev/Cut/Roots.lean) extends the conclusion to
smaller sizes. The last column gives the largest size certified by this
inequality, without making a claim about the next size.

| Coupling $\alpha$ | Excluded range of $t$ | Sites $N$ |
| --- | --- | ---: |
| $12/25=0.48$ | $(0,1/12]$ | 2,132 |
| $47/100=0.47$ | $(0,6/47]$ | 148 |
| $125/266=0.4699248\ldots$ | $(0,16/125]$ | 146 |

For $M=\max(N,7)\le4960$ take $b=367/5000$ first. This places the
root on the upper side of $a$ and gives $t\ge a+\sqrt{(h+7d)/M-d}$.
The [cutoff](LiftInterval.lean) takes the maximum of this bound when
available, the previous cutoff and $3553/50000+1/(128\sqrt N)$.
[LiftWindow](LiftWindow.lean) uses the new cutoff in the finite test for
a return to positive density and in the criterion for a single transition.

By the [limiting-root characterization](../roots/README.md), proving
$p<0.47$ requires the limit of the **largest** positive roots to exceed
$6/47$. Excluding small roots through any fixed size leaves that limit
undetermined.

## Reproduce the checks

Run the independent checks from the B28 root with Python 3.10 or later.
They use only the standard library.

~~~sh
python3 -B extensions/lift/verify.py --jobs 4
python3 -B extensions/lift/rebuild.py
python3 -B extensions/lift/test_lift.py -v
~~~

[verify.py](verify.py) checks the matrix inputs, the interpolation, the
weights, all table inequalities and the tail. [rebuild.py](rebuild.py)
reconstructs the 1,640,000 entries using rational arithmetic.
[test_lift.py](test_lift.py) covers the endpoints, the finite cutoffs
and deliberate corruptions.

After the [main build](../../README.md#verify-the-proofs), use Lean
4.38.0-rc2 to check the extensions in order.

~~~sh
export LEAN_NUM_THREADS=1
lake env python3 -B extensions/count/check.py --jobs 3 --resume
lake env python3 -B extensions/depth/check.py --jobs 3 --resume
lake env python3 -B extensions/lift/check.py --jobs 3 --resume
~~~

[check.py](check.py) writes generated modules and the build list to
`.lake/lift`. To replay each module from its direct imports run

~~~sh
lake env bash -ec '
  export LEAN_PATH="$PWD/.lake/lift/out:$PWD/.lake/depth/out:$PWD/.lake/count/out:$PWD/.lake/theorem1/out:$LEAN_PATH"
  while read -r module; do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/lift/modules.txt
'
~~~

To typeset the note use Typst 0.15 with Lato and Libertinus Serif.

~~~sh
typst compile --pdf-standard 1.5 extensions/lift/lift.typ
~~~
