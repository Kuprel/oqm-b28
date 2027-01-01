# The signed walk polynomial at a complex coupling

[Main theorem](SaddleLocal.lean) · [Centered powers](SaddleGaussian.lean) · [Exterior comparison](SaddleComparison.lean) · [Independent replay](records/replay.log)

Fix a positive number of bits $n$ and a coupling $t>0$. Use the walk and the two initial conditions from the [marked walk construction](../drift/README.md). Write $\lambda(t)$ for the Perron eigenvalue of the walk and $B$ for its marked part before multiplication by $t$. With the positive unit mode $u$, the [mean mark fraction](SaddleSlope.lean)

$$
a = t \langle u,B u\rangle / \lambda(t)
$$

lies strictly between zero and one. It varies continuously and strictly increasingly with $t$. The proof compares supporting lines of $\lambda$ at two couplings.

Let $F_k$ be the polynomial **chosenEmpty minus chosenSingle minus $d$ times bothStarts**. The first two terms distinguish one forward copy step anywhere in the pair of walks of length $k$. Each is potentially larger by a factor of order $k$ than the last term. Set $\theta=y/\sqrt{k}$.

[Theorem signed_limit](SaddleLocal.lean) proves, for each fixed real $y$ and $d$,

$$
\frac{e^{-2ika\theta} F_k(t e^{i\theta})}{\lambda(t)^{2k}}
\longrightarrow
e^{-2(a/2+b-a^2/2)y^2}
\frac{1-u^\top\Gamma u-2dR}{2} H^2 .
$$

Here $H$ is the vacuum entry of $uu^\top \mathbf 1$, $R$ is the ratio of the sum of its singleton entries to $H$, and $\Gamma$ is the coupling direction of the signed charge. The [second coefficient](SaddleGaussian.lean) $b$ is the quadratic coefficient for a relative perturbation of the coupling. If the excess of the two marked counts divided by bothStarts is eventually greater than $d+1$, [positive_limit](SaddleLocal.lean) gives a strictly positive limit at every $y$.

## Why the two marks can be subtracted

* [Perturbed powers](SaddleLimit.lean) use a quadratic correction to the leading projection. The one-step error times $k$ tends to zero. A telescoping estimate and the real walk bound control the powers. No infinite analytic expansion is required.
* [The inverse](SaddleInverse.lean) of $I-P+X$ exists for $P=W/\lambda$ and $X=uu^\top$ because $P^j\to X$. It gives both [correction terms](SaddleReal.lean) and a [continuous eigenvector](SaddleContinuity.lean).
* [The exterior product](SaddleExterior.lean) of the centered walk and the marked walk records the difference before taking the limit. The [two-walk bound](../pairdecay/README.md) bounds this product independently of $k$ on the full integration arc. Propagating both factors by $X$ annihilates it.
* [Removing one mark position](SaddleSlice.lean) leaves a difference involving ordinary walk powers. For each fixed position, both factors acquire the same Gaussian multiplier. The [tail estimate](SaddleTail.lean) lets the number of positions tend to infinity. This gives the square of the multiplier for the difference as a whole.

This is a fixed-size asymptotic statement. The sign needed to rule out a second transition for unbounded chain lengths remains open.

## Verification

The [audit](SaddleAudit.lean) checks 108 theorem statements. Independent replay checked 1411 declarations across 154 modules, including the prerequisites above the verified bound libraries. Follow the [synthesis guide](../synthesis/README.md) through the zero interval at $0.098$ using the pinned Lean version. From the repository root run

~~~sh
nice -n 10 lake env python3 -B extensions/saddle/check.py
~~~

The checker accepts `--lake` to select another directory containing the prerequisite outputs.
