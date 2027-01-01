# Why the inverse-charge comparison on the entire cone stops

[Main theorem](ConeLimitBound.lean) · [Finite obstruction](ConeLimitFailure.lean) · [Trial vector](ConeLimitProduct.lean) · [Axiom audit](ConeLimitAudit.lean) · [Kernel replay](records/replay.log)

Lean proves that for **every ring with $N\ge10^{65}$ sites**, neither the [original weighted row test](../coneweights/README.md) nor the [stronger test retaining squares](../conesquare/README.md) can pass. The obstruction applies to **all choices** of rotation grouping, recurrence, degrees, scales, weights and retained squares admitted by those tests. The large threshold is sufficient for the proof. It gives no estimate of the smallest failure.

The reason is that both tests control an inverse charge on **every** nonnegative vector of class amplitudes at **every** coupling. At $\beta=5/11$ one explicit vector has a strictly negative form. The energy comparison uses the form on a ground vector, so this obstruction leaves the proposed energy inequality and the one-transition question open.

## Product vector

Use the alternating gauge on odd occupation, with zero denoting an occupied site. The amplitude is the product of 1 on occupied sites and 2 on empty sites. Set the vector to zero on even occupation and denote the resulting vector in the physical gauge by $u$. Rotation leaves the unsigned amplitudes unchanged. Thus $u$ is a lift of a positive vector in every allowed grouping.

Let $Q_a$ be the physical charge, $H_a=Q_a^2/2$ and $B$ the linear Majorana sum. The theorem `negative_product` gives

$$
 \operatorname{Re}\langle u,Q_{5/11}^{-1}B u\rangle
 < -\tfrac3{10}\|u\|^2.
$$

The [finite version](ConeLimitFailure.lean) only needs $N\ge10^{10}$ and $2 E_N(5/11)\ge10^{10}$. The unconditional version uses the [six-site lower bound](../../Kitaev/SpinBase.lean) $e(5/11)>10^{-55}$ and the [finite-size error bound](../../Kitaev/Limit.lean).

## Concentration and the sign

Before restricting to odd occupation, the squared amplitudes give independent bits with occupation probability $1/5$. The [one-bit identities](ConeLimitMean.lean) give means $-3/5$ for the spin sign and $4/5$ for the amplitude ratio after flipping a bit. In the [local row formula](ConeLimitRow.lean) the energy per site has mean

$$
 m(a)=\frac{(1-a)^2+a^2}{2}
       -\frac35 a(1-a)-\frac{16}{25}a(1-a-3a/5).
$$

In particular $m(5/11)=29/1210$ and $m(1/2)=9/250$. [Centering the rows](ConeLimitCell.lean) makes the products for disjoint triples average to zero. There are at most five overlapping triples per site. The [variance estimate](ConeLimitVariance.lean) and the cost of parity restriction give

$$
 \|(H_a-Nm(a))u\|^2\le100 N\|u\|^2
 \qquad(a=5/11,\ 1/2).
$$

Write $v=Q_{5/11}^{-1}B u$. The lower bound on $E_N$ gives $10^{10}\|v\|^2\le N\|u\|^2$. The [pairing estimates](ConeLimitFluct.lean) now control the error in replacing $H_a$ by $Nm(a)$ against both $u$ and $v$. The [response identity](ConeLimitResponse.lean) follows from

$$
 Q_{5/11}-B/11=(10/11) Q_{1/2},\qquad B^2=NI.
$$

Combining it with the two means gives the negative sign above. This argument needs no enumeration of the large rings.

## Verification

From the B28 directory with the pinned Lean toolchain,

```sh
nice -n 10 lake build Kitaev.SpinBase Kitaev.Modulus Kitaev.GroundMomentum
nice -n 10 lake env python3 -B extensions/conelimit/check.py
```

The [checker](check.py) rebuilds the dependencies, audits 46 statements and replays 100 declarations across nine modules.
