# One representative of each reflected pair

[Operator identity](MirrorSitePair.lean) · [Simultaneous obstruction](MirrorSiteHalf.lean) · [Transition criteria](MirrorSiteTest.lean) · [Audit](MirrorSiteAudit.lean) · [Kernel replay](records/replay.log)

The cut with $n$ free bits has $n+1$ field directions, indexed from $0$ to $n$. Lean proves that for every $t>0$ and every positive unit ground vector $u$,

$$
u^{\mathsf T}\gamma_i u = u^{\mathsf T}\gamma_{n-i}u .
$$

The [explicit reflection](../reflectcut/README.md) sends each site operator to its partner and fixes $u$. It also sends a cut with a field change $r\gamma_i$ to the cut with the reflected change $r\gamma_{n-i}$. Thus singularity at one site implies singularity at the other with exactly the same $r$.

## Consequence for a second transition

[Theorem necessary](MirrorSiteTest.lean) proves that a second transition forces the following events on **every sufficiently large cut**. There is an interior root $t$, with positive unit kernel vector $u$, and a pair $i,n-i$ with $0<i\le n/2$ such that

* both local contributions to the derivative are negative,
* a common $0<r<1-t$ makes both [one-field changes](../onefield/README.md) singular, and
* at each site there is also a positive [directed change](../tiltfield/README.md) making the charge singular.

The directed changes can have different magnitudes. When $2i=n$ the two sites coincide.

[Theorem single](MirrorSiteTest.lean) allows a different obstruction to be excluded at each pair and each root. [Theorem single_left](MirrorSiteTest.lean) only requires nonnegative local slopes for $1\le i\le\lfloor n/2\rfloor$. Both tests must apply along an unbounded sequence of cut sizes. Proving this last step remains open.

## Reproduction

With the base Lean library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/mirrorsite/check.py
~~~

The checker rebuilds dependencies, audits 16 statements and replays all 30 declarations in four modules.
