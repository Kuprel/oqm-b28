# A negative inverse charge would be visible on an entire interval

[Finite matrices](InverseConeCharge.lean) · [Transport](InverseConeDefect.lean) · [Obstruction](InverseConeObstruction.lean) · [Rational grid](InverseConeTest.lean) · [Matrix certificates](InverseConeCertificate.lean) · [Kernel replay](records/replay.log)

Let $p>0$ be the first zero of the periodic ground energy density $e$. On the ring with $N=n+3$ sites write $Q_\beta$ for the [physical supercharge](../../Kitaev/Model.lean) and $B=\sum_j\beta_j$ for the sum of the linear Majoranas. Define

$$
 R_\beta=Q_\beta^{-1}B,\qquad f_\beta(u)=\operatorname{Re}\langle u,R_\beta u\rangle,
 \qquad 0<\beta<1/2.
$$

The inverse exists by the strict positivity of the finite periodic energy in this interval. Use vectors supported on odd occupation with nonnegative components after the [alternating gauge](../../Kitaev/PeriodicRows.lean). Denote this cone by $C_N$.

**If positive density returns after $p$, every fixed lower bound on the quadratic form fails.** More precisely, given any $K\ge0$, there exist a zero $\alpha\ge p$, a nontrivial closed interval $[a,b]\subset(\alpha,1/2)$ and $d>0$ with $e\ge d$ there. For every sufficiently large $N$ there is a nonzero ground vector $u_N\in C_N$ at $\alpha$ such that, simultaneously for every $\beta\in[a,b]$,

$$
 f_\beta(u_N)<-K\|u_N\|^2,\qquad
 Nd\,\|\alpha u_N+(\beta-\alpha)R_\beta u_N\|^2\le5\|u_N\|^2.
$$

In particular, it suffices to prove a **size-independent lower bound** $f_\beta(u)\ge-K\|u\|^2$ on the cone at just one coupling per subinterval of $(p,1/2)$, on unbounded sets of sizes. Even the coupling can depend on the size. The result is conditional. We do not have such a uniform lower bound.

## Why the same vector works

[Choose the last zero](InverseConeWindow.lean) before a point of positive density and call it $\alpha$. The finite [sign rule](../../Kitaev/FiniteEnergy.lean) gives an odd ground vector $u$ at $\alpha$ with the required signs. The identity

$$
 \beta Q_\alpha=\alpha Q_\beta+(\beta-\alpha)B
$$

implies $Q_\beta(\alpha u+(\beta-\alpha)R_\beta u)=\beta Q_\alpha u$. Taking the squared norm and using the spectral lower bound at $\beta$ gives

$$
 E_N(\beta)\,\|\alpha u+(\beta-\alpha)R_\beta u\|^2
 \le\beta^2 E_N(\alpha)\|u\|^2.
$$

The [finite size bound](../../Kitaev/Limit.lean) gives $E_N(\alpha)\le9$ and $E_N(\beta)\ge Nd-9$ when $e(\beta)\ge d$. This proves the [uniform estimate](InverseConeEstimate.lean) for $Nd\ge18$. Choosing the interval so that $(b-\alpha)K\le\alpha/2$ gives the strict sign as soon as $Nd\alpha^2>20$. The core estimate uses only one ground vector, selected before $\beta$ varies.

## A version using rational points and one matrix sum

Pick a block length $k\ge1$ and let $H_k=\sum_{i=1}^k1/i$. Choose $0<c<p$ and any allowance $K\le cH_k$. At a positive integer resolution $m$ consider blocks

$$
 \beta_i=(j+i)/m\quad (1\le i\le k),\qquad p<\beta_1\le\beta_k<1/2,
$$

with $j\ge0$ an integer. For **arbitrarily large** $m$, it suffices that every such block satisfy

$$
 \frac1m\sum_{i=1}^k f_{\beta_i}(u)\ \ge\ -K\|u\|^2\qquad (u\in C_N)
$$

at arbitrarily large $N$. The sizes may depend on the block. The [grid theorem](InverseConeTest.lean) proves that this implies a single transition. In particular any finite $K$ can be used if all fixed lengths are available.

Indeed, in case of a return take $j=\lfloor m\alpha\rfloor$ at the preceding zero. For any fixed $k$ the [whole block](InverseConeGrid.lean) lies in the positive interval at all sufficiently large resolutions. At each such resolution the density on the block has a positive lower bound, allowed to depend on $m$. For all sufficiently large $N$, the same vector then gives

$$
 (\beta_i-\alpha) f_{\beta_i}(u) < -c\|u\|^2.
$$

As $m(\beta_i-\alpha)\le i$, summing yields the [strict violation](InverseConeBlock.lean) with coefficient $cH_k$. The argument does not exchange the size and grid limits.

## Certifying a finite lower bound

Use $R=R_\beta$ for the single point test or $R=m^{-1}\sum_i R_{\beta_i}$ for a block. [The certificate](InverseConeCertificate.lean) asks for a positive semidefinite matrix $P$ such that

$$
 \operatorname{Re}(R+R^*+2K I-P)
$$

is entrywise nonnegative in the odd sector after the alternating gauge. This gives the lower bound on $C_N$ by evaluating the two parts separately. Individual summands of a block can fail the bound. For rational couplings all the test matrices are exact over the Gaussian rationals.

## Reproduce the proof

From the B28 directory with the pinned Lean toolchain,

```sh
lake build Kitaev.Modulus Kitaev.PeriodicDoublet
lake env python3 -B extensions/inversecone/check.py
```

The [checker](check.py) rebuilds the nine modules, audits 40 theorems and replays 102 declarations. It stops on any warning or unexpected axiom.
