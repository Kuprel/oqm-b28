# Long runs of growth would be necessary for a return to positive energy

[Integer comparisons](GrowthGain.lean) · [Sparse grid](GrowthGrid.lean) · [Energy bound](GrowthDensity.lean) · [Main theorems](GrowthReturn.lean) · [Kernel replay](records/replay.log)

Let $p$ be the first zero of the periodic ground-energy density $e$. We use $11/24\le p$, which follows from the [strict lower bound](../neighborhood/OpenBracket43.lean). If $e$ ever becomes positive above $p$, then a fixed-factor increase of normalized path counts must occur on **a positive fraction of consecutive indices** in every sufficiently large row below. The factor and fraction are uniform in the row number.

The argument gives two exact integer criteria for B28. Whether either criterion holds for the Kitaev counts remains open.

## The two comparisons

Use the [sparse grid](../probe/README.md). For a positive integer $m$, put

$$
N=36m^2,\qquad k=N^2,\qquad H=216m^3,\qquad j_i=Hi\quad(0\le i\le m).
$$

Write $c_j$ for the [number of marked paths](../survival/README.md) on this ring of length $k$ with $j$ marks. Define

$$
b_j=\frac{c_j}{N^k\binom{2k}{j}}.
$$

The last passing sample $J$ is the largest $i\le m$ for which $2^{32N}b_{j_i}\ge1$. Sample zero always passes. At index $j\ge1$ the second comparison, called $\operatorname{Quiet}(d,j)$, is

$$
d j c_j\ \le\ d(2k+1-j)c_{j-1}+k c_j .
$$

For $d\ge4$, a row is **calm** if this holds at $j=j_1,\ldots,j_J$. Thus the entire test needs only the sampled counts and their immediate predecessors.

[The first criterion](GrowthReturn.lean) states

$$
e=0\text{ on }[p,1/2]\quad\Longleftrightarrow\quad
\forall d\ge4\ \exists m\ge8d\text{ with a calm row}.
$$

In fact, for each fixed $d$, the left side implies that **every** sufficiently large row is calm.

## A finite energy bound

Put $\beta_i=1/2-i/(24m)$. For a calm row with $m\ge8d$, the [estimate](GrowthDensity.lean) at any $\alpha\in[\beta_J,1/2)$ satisfying $d(1-2\alpha)\ge4$ is

$$
4d(1-2\alpha)e(\alpha)\le1.
$$

The cell containing $p$ passes. In particular $\beta_J<p+1/(48m)$. If $p<\alpha<1/2$ and $e(\alpha)>0$, choose one integer $d\ge4$ large enough that

$$
d(\alpha-p)\ge1,\quad d(1-2\alpha)\ge4,\quad 4d(1-2\alpha)e(\alpha)>1 .
$$

Every row $m\ge8d$ then fails to be calm. This gives a threshold for all such rows from one point of positive density.

## What a failure forces

If a sampled comparison fails at $j_i$ with $1\le i\le J$, [the run theorem](GrowthGrid.lean) shows that $i+\lfloor m/d\rfloor<J$. Every sample from $i$ through $i+\lfloor m/d\rfloor$ fails the first comparison. At **every integer** $j$ from $j_i$ through $j_{i+\lfloor m/d\rfloor}$, the second comparison with $2d$ fails. Thus

$$
\frac{b_j}{b_{j-1}}>\frac{1}{1-k/(2dj)}\ \ge\ \frac{1}{1-3/d}
$$

because $j\le k/6$. The first denominator is positive by the strict failure and positivity of $c_{j-1}$. The block contains $1+H\lfloor m/d\rfloor$ indices, at least $k/(12d)$ for $m\ge8d$.

Call these conclusions a run. The [second criterion](GrowthReturn.lean) replaces “a calm row” by “a row with no run” in the first criterion. At fixed $d$ a run forces more than $m/d$ missing samples before $J$. The [missing fraction](../probe/ProbeOmitted.lean) tends to zero when there is a single transition. This proves the necessary direction of both criteria. The energy estimate and the run theorem give the converse.

## Why increases persist

Each ordinary move has a marked copy. Group paths according to the number $r$ of marked moves that are **not** such copies. For $a_r$ paths of this kind before choosing which ordinary moves to mark as copies, the weight among paths with $j$ marks is $w_r(j)=a_r\binom{k-r}{j-r}$, with zero weight for $r>j$. Write $I_j$ for the mean of $r$ under these weights, normalized by $c_j$.

The [first moment](GrowthMean.lean) and [second moment](GrowthVariance.lean) give

$$
(j+1-I_{j+1})c_{j+1}=(k-j)c_j,\qquad
\sum_r(r-I_{j+1})^2 w_r(j+1)=(k-j)c_j(I_{j+1}-I_j).
$$

Hence $I_j$ cannot decrease. After the binomial normalization the relevant difference is

$$
D_j=\left(1+\frac{k}{k-j+1}\right)I_j-\frac{kj}{k-j+1}.
$$

We have $j b_{j-1}=(j-D_j)b_j$. Thus the second comparison is $dD_j\le k$. [Monotonicity of the mean](GrowthPersist.lean) implies

$$
D_i\le D_j+2(j-i)\qquad (i\le j\le k/4).
$$

Consequently $dD_i>k$ implies $2dD_j>k$ as long as $4d(j-i)\le k$ and $j\le k/4$. This step includes every intermediate index.

## From ratios to energy

Write $h_j=\log b_j$. A passing index has $h_j\ge-32N$. The [mode bounds](GrowthScale.lean) give $h_j\le3N$ for $1\le j\le k$, and, for $x=1-2\alpha\in(0,1/12]$ and $r=\lfloor(2k+1)x\rfloor$,

$$
h_r+2k e(\alpha)\le5N.
$$

If $dD_i>k$ at a passing index $1\le i\le k/6$ with $N\ge400d^2$, persistence forces $\Delta h_j\ge1/(2d)$ at each of the next $100dN$ steps. These steps stay within $k/4$. The gain of $50N$ contradicts the available $35N$. Applying this with $2d$ proves the failure of all the samples in the run, including a contradiction if it reaches $J$.

Conversely, on a calm row, rounding up to the next sample [bounds](GrowthControl.lean) every $D_j$ before or at $j_J$ by $4k/(3d)$. In the range $r<j\le j_J$ of the energy estimate, $r\ge kx$ and $dx\ge4$. The [logarithmic increment bound](GrowthScore.lean) now gives $3dx\,\Delta h_j\le8$. Summing and using $6j_J\le k$ yields

$$
6dx\,k e(\alpha)\le111dx\,N+8j_J\le\tfrac32 k ,
$$

where $666dx\le N$. This proves the claimed finite bound.

## Verification

The [audit](GrowthAudit.lean) checks all 52 theorems in the namespace `Theory.KitaevPauli.Ring.Growth`. Independent kernel replay checks 964 declarations across 75 modules, including 64 dependencies. The proof uses no numerical path-count data.

From the repository root with the base library built, run

~~~sh
nice -n 10 lake env python3 -B extensions/growth/check.py
~~~
