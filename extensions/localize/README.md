# Confining all positive roots by a single test vector

The signed charge on $n$ free bits has exactly one positive determinant root for each $0\le n\le 30$. Here $n+1$ counts the cut sites. For $n=0$ and $1$ the roots are $1$ and $1/\sqrt2$, respectively. The [determinant calculation](../krylov/README.md) previously reached 16 free bits. The method below avoids forming a determinant. The largest calculation used 1,073,741,824 coordinates.

[Integer results](roots.log) · [Lean replay](records/replay.log) · [Axiom lists](records/axioms.txt)

There are two distinct levels of verification. Lean proves the general localization, tree and uniqueness implications. The finite instances use a separate integer calculation in C++ and the coordinate identifications below. We have not imported these large vectors into Lean. No conclusion at unbounded sizes follows from the table alone. The upper bound on the first zero uses a separate [uniform trial state construction](../below/README.md).

## All positive roots lie inside the indicated open intervals

The parameter is $t=1/\alpha-2$. Each row follows from a separate enclosure with strict endpoints. The integer results include the center and two error radii in units of $10^{-16}$.

| Free bits | Cut sites | Lower endpoint | Upper endpoint | Tree load |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 3 | 0.5773502691896254 | 0.5773502691896260 | 1 |
| 3 | 4 | 0.5023327978185729 | 0.5023327978185733 | 1 |
| 4 | 5 | 0.4526308977885881 | 0.4526308977885891 | 2 |
| 5 | 6 | 0.4169556425458928 | 0.4169556425458940 | 2 |
| 6 | 7 | 0.3899365933379347 | 0.3899365933379365 | 2 |
| 7 | 8 | 0.3686706195844493 | 0.3686706195844511 | 3 |
| 8 | 9 | 0.3514402384011912 | 0.3514402384011934 | 3 |
| 9 | 10 | 0.3371596859792798 | 0.3371596859792834 | 3 |
| 10 | 11 | 0.3251065162312190 | 0.3251065162312226 | 4 |
| 11 | 12 | 0.3147800519225177 | 0.3147800519225271 | 4 |
| 12 | 13 | 0.3058215943213639 | 0.3058215943213687 | 4 |
| 13 | 14 | 0.2979669669650174 | 0.2979669669650238 | 5 |
| 14 | 15 | 0.2910170135646361 | 0.2910170135646471 | 5 |
| 15 | 16 | 0.2848185631632657 | 0.2848185631632765 | 6 |
| 16 | 17 | 0.2792517536362208 | 0.2792517536362346 | 7 |
| 17 | 18 | 0.2742213557124717 | 0.2742213557124933 | 7 |
| 18 | 19 | 0.2696506917766679 | 0.2696506917766993 | 8 |
| 19 | 20 | 0.2654772830513741 | 0.2654772830514117 | 9 |
| 20 | 21 | 0.2616496753970176 | 0.2616496753970732 | 10 |
| 21 | 22 | 0.2581250857877879 | 0.2581250857878567 | 11 |
| 22 | 23 | 0.2548676310053011 | 0.2548676310054007 | 12 |
| 23 | 24 | 0.2518469763889680 | 0.2518469763891006 | 13 |
| 24 | 25 | 0.2490372923006876 | 0.2490372923008698 | 14 |
| 25 | 26 | 0.2464164391541655 | 0.2464164391544175 | 15 |
| 26 | 27 | 0.2439653243824233 | 0.2439653243827725 | 17 |
| 27 | 28 | 0.2416673902585311 | 0.2416673902590149 | 18 |
| 28 | 29 | 0.2395082023736304 | 0.2395082023743014 | 20 |
| 29 | 30 | 0.2374751163139685 | 0.2374751163149009 | 21 |
| 30 | 31 | 0.2355570056488708 | 0.2355570056501634 | 23 |

## A certificate for every root at a given size

Write $x_i$ for bit $i$, starting at the left end of the cut and stored with place value $2^i$. Use $x_{-1}=0$, the sign $P_j(x)=(-1)^{\sum_{i<j}x_i}$, and the flip $X_j$ of bit $j$, with $X_n=I$. The [charge recursion](../../Kitaev/Cut/Cube.lean) reads

$$
D(t)=\sum_{j=0}^{n-1}P_j X_j (t+2x_{j-1})+P_n(t-1+2x_{n-1}),\qquad
\Gamma=\sum_{j=0}^n P_j X_j .
$$

In particular, adding bit zero gives diagonal blocks $D_{\rm old}(t)$ and $-D_{\rm old}(t)-2X_{\rm old,0}$ and off-diagonal blocks $tI$. The [direction calculation](CutDirection.lean) gives $\Gamma^2=(n+1)I$. For $t>0$, the square of the charge is a connected real symmetric matrix with nonpositive off-diagonal entries. At a singular parameter it has a one-dimensional kernel spanned by a positive unit vector $u$, also in the kernel of $D(t)$. A [least positive root](../../Kitaev/Cut/Roots.lean) always exists.

The [reflection](CutWalsh.lean) used here has entries
$$
F_{xy}=2^{-n/2}(-1)^{\sum_{i+j<n}x_i y_j}.
$$
It is symmetric and orthogonal. The recursion in `walsh_step` removes the last bit on the row side and the first on the column side. The added sign is the parity of the entire row times the first column bit. This gives precisely the displayed exponent by induction. Equivalently, $FX_jF=P_{n-j}$ and $FP_jF=X_{n-j}$. These interchange the summands in $\Gamma$ and preserve
$$
D(t)=(1+t)\Gamma-X_0-P_n-\sum_{j=1}^n P_{j-1}X_j .
$$
Thus $Fu=u$, since the vacuum row is positive and the kernel is simple.

Take a center $c$, a trial vector $w$, and any correction vector $a$. Set
$$
z=2\Gamma w+a-F^\top a.
$$
If $z_i>0$ and $2|(D(c)w)_i|\le d z_i$ at every coordinate, then **every** positive root $t$ satisfies $|t-c|\le d$. Indeed, $u^\top z=2u^\top\Gamma w>0$, and
$$
0=u^\top D(t)w=u^\top D(c)w+(t-c)u^\top\Gamma w.
$$
All the inequalities can be made strict by increasing the radius. This is [Enclosure.covers](CutLocation.lean).

Two sufficient conditions for the interval conjecture follow. If these bounds can be made arbitrarily narrow along unbounded sizes, the first and last positive root have the same limit by [single_of_enclosures](CutLocation.lean). For an exact nonzero kernel vector $w$ at any one parameter, even a nonnegative $z$ with one positive entry suffices for uniqueness by [Ray.unique](CutRay.lean). Proving this weaker sign condition at unbounded sizes would also imply a single transition.

## A tree estimate for uniqueness

Use $M=D(c)^2$ and $w>0$. For each nonzero configuration $i$, let $p(i)$ toggle its least occupied bit and the next bit if present. The least occupied position increases, so the tree rooted at zero has depth at most $n$. Expansion of the [square recursion](../../Kitaev/Cut/Site.lean) gives
$$
-M_{i,p(i)}\ge 2c.
$$
In fact a flip at positions $j,j+1$ has coefficient $-2(c+2x_{j-1})$, with a single final flip at $j=n-1$. This follows by adding bit zero. The off-diagonal block gives the first flip. In the lower diagonal block the term $-4J$ adds the extra weight for the next flip. The single terminal flip at one bit comes from $T_0=I$.

Let $m_i$ be the sum of $w_j^2$ in the subtree including $i$. The checker requires
$$
m_i\le128w_iw_{p(i)}\quad(i\ne 0),\qquad
Mw\ge-10^{-7}w,\qquad c\ge1/5 .
$$
Hence $m_i\le320(-M_{i,p(i)})w_iw_{p(i)}$ at every nonroot vertex. For any real vector $x$, put $f_i=x_i/w_i$. Summing the squared path estimate from the root to each vertex gives
$$
\sum_i w_i^2(f_i-f_0)^2\le
30\sum_{i\ne0}m_i(f_i-f_{p(i)})^2
\le 30\cdot320\sum_{i,j}(-M_{ij})w_i w_j(f_i-f_j)^2 .
$$
The [Lean proof](CutTree.lean) uses mass conservation and telescopes the squared difference divided by the depth. It includes both directions of every edge in the last sum. Expanding that sum gives [the identity](CutEnergy.lean)
$$
2x^\top Mx-2\sum_i w_i f_i^2(Mw)_i
\le 2(x^\top Mx+10^{-7}\|x\|^2).
$$

Normalize $w$ to unit length, scaling $a$ by the same factor and the masses by its square. At any root in the coarse interval with $d\le10^{-5}$, take $x=u$. Then $u^\top M u=(n+1)(t-c)^2$. The squared distance to the span of $w$ is at most
$$
B=2\cdot30\cdot320\big(31\cdot10^{-10}+10^{-7}\big).
$$
Since $u^\top w\ge0$, $\|u-w\|^2\le 2B$. Thus $\sqrt{n+1}\,\|u-w\|\le2/5$. The checker requires $w^\top\Gamma w\ge1$ after normalization. For unit positive kernel vectors $u,v$ at parameters $t,s$ this gives
$$
u^\top\Gamma v\ge1-2(2/5)=1/5.
$$
Pairing $D(t)-D(s)$ against $u,v$ proves $t=s$. The root is simple as well. The kernel is one-dimensional and its derivative pairing $u^\top\Gamma u$ is positive, so expanding the determinant in an orthonormal basis starting with $u$ gives a nonzero linear term. The Lean conclusion records uniqueness and the positive derivative pairing. This last determinant expansion is a mathematical consequence.

Finally $u^\top\Gamma w\ge3/5>1/2$. The same pairing bounds $|t-c|$ by $2\|D(c)w\|$ for the normalized vector. See [angle_of_flow](CutAngle.lean) and [certificate30](CutUnique.lean).

## Integer implementation

The [proposal](proposal.cpp) uses a preconditioned conjugate gradient solve with the vacuum coordinate fixed and a correction from the signed Rayleigh quotient. Its floating-point results have no authority in the proof. The [verifier](verify.cpp) accepts a native-endian stream consisting of signed 64-bit integers $n,p,w_0,\ldots,w_{2^n-1}$. It checks the length and requires $2\le n\le30$, $T/5\le p\le T$, $T=10^{16}$, $1\le w_i\le2^{56}$ and $\sum_i w_i^2<2^{119}$. Use $c=p/T$.

* Compute $r_i=|(TD(c)w)_i|$ and $e_i=\lceil r_i/T\rceil$. A row of $D(c)$ has at most $n+1$ entries, each of magnitude at most 3, on the same vertex and its one-bit neighbors. Checking $3\sum e_j\le10^{-7}w_i$ on that set gives the row inequality for $M$. Check the slope before normalization against $\sum_i w_i^2$.
* The initial correction $a_i$ is the sum over flips in $\Gamma w$ with an extra factor $2x_j-1$. A Walsh transform followed by reversed prefix parity indexing gives the unnormalized transform $b=2^{n/2}Fa$. Put $k=\lfloor\sqrt{2^{n+64}}\rfloor$. Round $b_i 2^{32}/k$ upward for nonnegative $b_i$, using $k+1$ for negative $b_i$. This bounds $(Fa)_i$ from above and $z_i$ from below. When a lower bound is too small the verifier adjusts the proposed correction and restarts the transform. No partially adjusted pass is accepted.
* If the lower bounds $\ell_i$ all exceed or equal $w_i/16$, the coarse numerator is $1+\max_i\lceil 2r_i/\ell_i\rceil$. For $n=29,30$ we use the upper bound $T e_i$ in place of $r_i$ so the verifier can discard the exact residuals. The refined numerator also allows $1+\lceil 2T(\lfloor\|e\|\rfloor+1)/\lfloor\|w\|\rfloor\rceil$. The added unit makes each reported endpoint strict.
* All large products use signed 128-bit arithmetic with overflow traps enabled. Subtree masses are bounded by the checked total mass. Each signed direction entry has magnitude at most $31\cdot2^{56}$, and each scaled residual is less than $2^{117}$. Partial sums of the slope are checked below $2^{125}$ after each addition of magnitude below $2^{117}$. Each $e_i<2^{36}$, so $\sum e_i^2<2^{102}$. Every correction entry is checked below $2^{62}$ in magnitude, keeping the transform below $2^{92}$ and its shifted numerator below $2^{124}$. Each square root is checked against both adjacent squares. The bit permutation uses 32-bit unsigned operations.

## Reproduction

From the project root, [build the pinned Lean dependencies](../../README.md#verify-the-proofs) first. The general implications need no data files.

~~~sh
nice -n 19 lake env python3 -B extensions/localize/check.py
nice -n 19 python3 -B extensions/localize/dense.py
nice -n 19 python3 -B extensions/localize/cross.py
~~~

The [small tests](dense.py) form the integer matrices by the original block recursion, evaluate the reflection directly and check rejection of malformed inputs. The [comparison](cross.py) checks strict containment in all 15 overlapping determinant intervals and strict ordering of the new intervals. The [independent Lean replay](records/replay.log) covers 117 declaration types across eight modules with no skipped entries. All 44 [audited theorems](records/axioms.txt) depend only on `propext`, `Classical.choice` and `Quot.sound`.

To generate new proposals and check every size, use a 64-bit Linux environment with GCC supporting signed 128-bit integers. The final size requires about 48 GiB of vector storage plus overhead. Choose a smaller last size for a faster run. The exact endpoints can vary slightly with floating-point compilation.

~~~sh
nice -n 19 bash extensions/localize/assay.sh 2 30 > /tmp/b30-localize.log
nice -n 19 python3 -B extensions/localize/cross.py /tmp/b30-localize.log
~~~
