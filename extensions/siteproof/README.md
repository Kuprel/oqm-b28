# Certifying a positive slope at one site

[Witness](SiteProofSign.lean) · [Integer tests](SiteProofEndpoint.lean) · [Transition theorem](SiteProofRoot.lean) · [Kernel replay](records/replay.log) · [Finite checks](records/integers.log)

Let $D=D_n(t)$ be the signed cut charge on $n$ free bits at a positive determinant root $t$. Take a strictly positive kernel vector $u$. At an interior site $0<i<n$ let $L$ be the [part of the field that creates an occupation](../tiltfield/TiltFieldDirection.lean).

## One vector, two consequences

Find a real vector $a$ satisfying the following entrywise inequalities.

$$
 L^{\mathsf T}a\ge0,\qquad L^{\mathsf T}u+D a>0 .
$$

For any $r\ge0$ and any positive kernel vector $v$ of $D+rL$, pairing the second inequality with $v$ gives

$$
 0 < u^{\mathsf T}L v-r a^{\mathsf T}L v
 \le u^{\mathsf T}L v .
$$

At $r=0$ take $v=u$. Then $u^{\mathsf T}\gamma_i u=2u^{\mathsf T}Lu>0$. For $r>0$, the two kernel equations force $u^{\mathsf T}Lv=0$, a contradiction. [Lean proves both conclusions](SiteProofSign.lean) and [the implication for the bulk](SiteProofRoot.lean). A single transition would follow from these certificates at all interior sites and all roots strictly between the first and last positive roots for arbitrarily large $n$. The unbounded case remains open.

## An integer test

The [cut enclosure](../cutbarrier/README.md) supplies integers $P,H$ and vectors $w,z$ with

$$
 |2^{96}t-P|<H,\qquad |c u-w|\le z
$$

for one $c>0$. Each row of $L^{\mathsf T}$ has at most one nonzero entry. With an integer vector $f$ check $L^{\mathsf T}f\ge0$. At each endpoint $b=P-H,P+H$, require

$$
 2^{96}\left(L^{\mathsf T}w-|L^{\mathsf T}|z+D_n(b/2^{96})f\right)>0.
$$

The absolute values here are entrywise. The [lower bound](SiteProofLower.lean) handles the signs of the prefix. [Affinity](SiteProofEndpoint.lean) gives the strict inequality throughout the interval. [Rescaling](SiteProofRoot.lean) then gives a witness $a=f/c$.

## Reproduction

With the base library built, run at the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/siteproof/check.py
~~~

The [Lean checker](check.py) rebuilds dependencies, audits 14 statements and replays all 49 declarations in the four new modules.

A separate [search and exact integer check](confirm.py) passes every interior site of the cuts with 2 through 18 free bits, a total of 153 cases. The [log](records/integers.log) gives the least unnormalized endpoint margin over all rows and sites at each size. The input hash refers to the cut enclosure. The search uses floating-point arithmetic, so regenerated vectors and positive margins can vary. Each vector has to pass the same integer tests.

Using NumPy 2 and SciPy, reproduce this check with

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
nice -n 10 python3 -B extensions/siteproof/confirm.py extensions/cutseq $(seq 2 16)
nice -n 10 python3 -B extensions/siteproof/confirm.py extensions/cutfast 17 18
~~~
