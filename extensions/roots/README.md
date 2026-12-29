# Both B28 questions in terms of finite determinants

Let $e(\alpha)$ be the energy density and $p$ its first zero on $[0,1/2]$.
Write $\varepsilon=1/\alpha-2$ and $f(\varepsilon)=e(1/(2+\varepsilon))$.
The parameter runs in the opposite direction to the coupling.

For each $n\ge0$ let $a_n$ and $b_n$ be the smallest and largest positive
roots of $\det D_n(\varepsilon)$. The [charge](../../Kitaev/Cut/Cube.lean)
acts on $n$ free bits, corresponding to a cut chain of $n+1$ sites. Both
roots exist and decrease strictly with $n$. Put $a=\inf_n a_n$ and
$b=\inf_n b_n$. A single positive root gives $a_n=b_n$.

**The first zero is $p=1/(2+b)$.** The largest interval of zeros ending
at $1/2$ is $[1/(2+a),1/2]$. These statements require no numerical
certificates and no assumption on the shape of the zero set.

| Question | Equivalent condition on the limits | Equivalent test using only finite roots |
| --- | --- | --- |
| Is $p<0.47$? | $b>6/47$ | There is a fixed $d>6/47$ such that arbitrarily large $n$ have a root at or above $d$. |
| Is the zero set an interval? | $a=b$, or equivalently $b_n-a_n\to0$ | For each $n$ there is some $m>n$ with $b_m<a_n$. |

The fixed margin in the first test matters. If $b=6/47$, then every $b_n$
is strictly larger than $6/47$ but $p=0.47$. In the second test, even
**at most two distinct positive roots at arbitrarily large sizes** would
suffice.

The [certified bounds](../interval/Bracket.lean), together with the
formula for $p$, give

$$
\frac{8}{125}\le a\le b<\frac{798}{4601}.
$$

Thus all positive roots eventually lie in this open window.
At each size $n$, the [finite-size estimate](../interval/Interval.lean)
excludes all positive roots strictly below
$d_n=8/125+\sqrt{1827/(409600(n+1))}$.
The [window criterion](../interval/WindowTest.lean) restricts the test
for a single transition to pairs in $[d_n,798/4601)$.

## A test at one finite size

The [finite return proof](../../checks/FiniteReturn.lean) bounds how high
the density can rise after a zero. Let $m\ge1$ be the number of free bits
and $N=m+1$ the number of sites. If $\det D_m$ has at most two distinct
positive roots, then for every $\alpha\in[p,1/2]$,

$$
N e(\alpha)<2\alpha^2.
$$

This needs a count at just one size. There is also a test using only
the interval $[d_m,798/4601)$. Let $C\ge2$. If every pair
of distinct roots $u<v$ in that interval satisfies

$$
\sqrt{N}(v-u)<2(C-\sqrt{3}),
$$

then $2N e(\alpha)<C^2\alpha^2$ throughout $[p,1/2]$. For $C=2$ the test
allows any number of roots within a width less than
$(4-2\sqrt{3})/\sqrt{N}$. With zero or one root in the interval the pair
condition holds automatically. The existing counts through ten free bits
are too small to improve the [numerical ceiling](../interval/Interval.lean).
No large-size root count is assumed in the proof of that ceiling.

To see the mechanism, put $F(x)=(2+x)\sqrt{2f(x)}$. The
[reciprocal-coupling estimate](../../Kitaev/Modulus.lean) makes $F$
1-Lipschitz. At a root, $\sqrt N F\le\sqrt3$. Where the signed ground
eigenvalue is negative it lies in $(-1,0)$. Both end operators have
nonnegative expectation on its positive eigenvector, by reflection,
and they anticommute. Restoring the ends costs less than three in the
squared norm of the charge. The cut estimate then gives $\sqrt N F<2$.

If $\sqrt N F(x)\ge C$ after a zero, the signed eigenvalue at $x$ must
be positive. It is negative at the parameter corresponding to the zero
and before the first positive root. Consequently two roots straddle
$x$ and a third lies beyond the parameter of the zero. Each of the
first two is at distance at least $(C-\sqrt3)/\sqrt N$ from $x$.
The certified endpoints put both in the unresolved interval.

There is a sharper **equivalent criterion for a single transition**.
At each size discard the largest distinct positive root. Give the
remaining set width zero when it has at most one point. The zero set
is $[p,1/2]$ if and only if these widths become arbitrarily small at
arbitrarily large sizes. The theorem `single_iff_cluster` proves this
without a rate assumption. If density returns, the first root and an
intermediate root stay a fixed distance apart for all sufficiently
large sizes, even after the largest root is discarded.

The Lean file uses $m=n+1$ and $N=n+2$. Run the [upper certificate
check](../../checks/cut/README.md#checking-the-certificates) to audit
the statements in `.lake/theorem1/FiniteReturn.log`.

## Why the finite signs determine the density

For reference the recursion is

$$
D_0=\varepsilon-1,\qquad
D_{n+1}=\begin{pmatrix}D_n&\varepsilon I\\
\varepsilon I&-D_n-2T_n\end{pmatrix},
\qquad T_0=1,\qquad T_{n+1}=X\otimes I,
$$

where $X$ exchanges the two bit values. At $\varepsilon>0$ the ground
space of $D_n^2$ has a unique positive unit vector $u$. Write $D_nu=s_nu$.
We track the sign of this signed eigenvalue. For
$0<\varepsilon<1$, [Criterion.lean](../../Kitaev/Cut/Criterion.lean) proves

$$
f(\varepsilon)=0\quad\Longleftrightarrow\quad s_n<0\ \text{for every }n.
$$

The negative signs give bounded trial energies since
$\varepsilon-1\le s_n<0$. For the converse, one $s_n\ge0$ gives a
strictly positive $s_{n+1}$ by [strict growth](../../Kitaev/Cut/Length.lean).
Here is how one positive signed eigenvalue $s=s_m$ gives an extensive
lower bound.

1. Begin with $W=uu^\top$ at size $m$ and $c=\min_i u_i^2>0$.
   Let $L$ be the other end operator, with $L_0=1$ and
   $L_{n+1}=Z\otimes L_n$ for $Z=\operatorname{diag}(1,-1)$.
   [Dual.lean](../../Kitaev/Cut/Dual.lean) constructs an orthogonal map
   $H$ which interchanges the ends, commutes with $D$ and preserves the ground
   state of $D^2$ up to sign.
2. Write $\{U,V\}=UV+VU$. Keep $W$ symmetric and commuting with $H$,
   with $W^2-cI$, $\{T,W\}$ and $R$ entrywise nonnegative, and require
   $\{D,W\}=2sW^2+R+S$ and $HS=RH$. Initially $R=S=0$.
   Both errors have nonnegative expectation on the positive ground
   vector. Completing the square with $D-sW$ on that vector gives
   $D^2\succeq s^2cI$.
3. [Join.lean](../../Kitaev/Cut/Join.lean) joins two copies using a middle
   bit, and [Doubling.lean](../../Kitaev/Cut/Doubling.lean) uses
   $W'=W\otimes X\otimes I+I\otimes Z\otimes W$.
   The two terms anticommute, so the new value of $c$ is $2c$.
   The new boundary terms are
   $(I-L\otimes Z)\otimes\{T,W\}$ and
   $\{L,W\}\otimes(I-X\otimes T)$. The first is entrywise nonnegative,
   the second its reflection. Thus the same conditions hold at size
   $2m+1$.
4. After $k$ doublings there are $2^k(m+1)$ sites and the lower bound
   is $2^ks^2c$. [Sector.lean](../../Kitaev/Cut/Sector.lean) shows that
   the cut energy is attained in the real model with $A=D+T+L$.
   For each $t>0$, $t\|Dv\|^2\le(1+t)(\|Av\|^2+4t\|v\|^2)$.
   Divide by the number of sites, let $k$ tend to infinity at fixed $t$,
   then let $t$ tend to infinity. This gives
   $(m+1)e(\alpha)\ge\alpha^2s^2c/2>0$.

## Why the roots locate every transition

At a positive determinant root $s_n=0$, so the density is **positive**.
Yet for $n\ge1$ the ends anticommute, and a zero mode gives a trial
state of cut energy $\alpha^2$. The finite-size error gives the
[bound](../../Kitaev/Cut/RootEnergy.lean)

$$
0<(n+1)f(\varepsilon)\le\frac32\alpha^2.
$$

Consequently a limit of positive roots along sizes tending to infinity
has density zero and positive density arbitrarily close. The converse
holds for every such transition in $0<\varepsilon<1$. At the transition
every finite sign is negative. At a sufficiently close point of positive
density the signs are eventually nonnegative. Sign continuation forces
a determinant root between the two points at every sufficiently large
size. Choosing a nearest root at each size gives a convergent sequence
without passing to a subsequence.

[Extremes.lean](../../Kitaev/Cut/Extremes.lean) shows that a negative sign
forces a root at a strictly larger parameter. In particular $b_{n+1}<b_n$,
since the sign at size $n$ is negative at $b_{n+1}$. Every positive
parameter of zero density is below every $b_n$, while $b$ itself has
zero density. This proves the formula for $p$. At the other end the
[smallest roots](../../Kitaev/Cut/Roots.lean) give zero density throughout
$[0,a]$ in the parameter. Their own positive densities prevent extending
that interval.

Finally, if $a<b$, choose a fixed $x=a_j$ strictly between $a$ and $b$.
Then $f(x)>0$ and $f(b)=0$. At all sufficiently large sizes the same
sign argument gives a third root $y_n$ with

$$
a_n<x\le y_n<b<b_n.
$$

This proves the two-root sufficient condition. The argument allows
$y_n$ to approach $b$. See [Transitions.lean](../../Kitaev/Cut/Transitions.lean)
for the exact tests in the table and the third-root theorem.

## Independent check at small sizes

[finite.py](finite.py) constructs the recursion over the integers.
Write $D_n(\varepsilon)=B+\varepsilon C$ with $B=D_n(0)$ at a fixed size.
The program checks $C^2=(n+1)I$, so $C$ is invertible. The positive
roots are those of the characteristic polynomial of $-CB$
at $t=(n+1)\varepsilon$. After zero coefficients are removed, one sign
change gives at most one positive root by Descartes' rule. The negative
constant coefficient and positive leading coefficient guarantee existence.
The code reports an inconclusive test as an error. It brackets the unique
root with exact integer evaluations.

The [output through ten free bits](finite.log) shows one sign change
at each size. For $n=10$ the degree is 1,024 and the root lies in
$(0.32510651,0.32510652]$. The two backends agreed on every coefficient
through $n=8$. Neither finite calculation is used in the Lean proofs.
These checks cover too few sizes to establish an asymptotic root count.

## Reproduce the checks

Run the following from the B28 directory with its pinned Lean toolchain.
The [axiom audit](../../verification/lean438/Transitions.log) uses a local
copy of the audit command. The [kernel replay](../../verification/lean438/ReplayExtension.log)
starts from Mathlib and includes the library dependencies. The [additional interval](../interval/README.md) has a separate replay.

```sh
lake build Kitaev.Cut.Transitions Kitaev.Modulus Kitaev.Gap.FiniteWindow
mkdir -p .lake/transitions
lake env lean -j1 -R checks -o .lake/transitions/ProofAudit.olean checks/ProofAudit.lean
lake env bash -c 'LEAN_PATH="$PWD/.lake/transitions:$LEAN_PATH" lean -j1 checks/Transitions.lean'
lake env lean -j1 --run checks/Replay.lean --extension
```

The default integer check uses only the Python standard library.
The [regression tests](test_finite.py) check the recursion against an
independent expansion in bit flips and diagonal signs, verify the first
two polynomials, and ensure that an inconclusive count fails. They also
compare all coefficients through eight bits when both backends are available.
For the longer run install `python-flint` in a separate environment
(tested with version 0.9.0).

```sh
python3 -B -m unittest extensions.roots.test_finite
python3 -B extensions/roots/finite.py --through 8
python3 -B extensions/roots/finite.py --flint --through 10
```
