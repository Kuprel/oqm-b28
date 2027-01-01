# Three-vector cut certificates for 2 through 20 free bits

[Proposer](propose.py) · [Integer checker](verify.py) · [Run log](verification.log) · [General theorem in Lean](../cutbarrier/CutBarrierScale.lean)

The integer checker confirms every hypothesis of the [three-vector test](../cutbarrier/README.md) at each of the 19 sizes. The largest vectors have 1,048,576 entries each. At 20 free bits, the cut has a unique positive root $t$ with positive derivative pairing and

$$
|2^{96} t-20730023004161624906016964917|<2902.
$$

This is a statement about the finite signed cut. It gives a radius less than $3.67\times 10^{-26}$ in the cut parameter. The checks recorded here are external integer computations. The Lean theorem for general size takes their inequalities as hypotheses. To prove a single transition by this route one would need certificates along an unbounded sequence.

## Reproduction

From this directory, using Bash, Python 3.12, NumPy 2 and SciPy,

```sh
dest=$(mktemp -d)
nice -n 10 python3 -B propose.py "$dest" {2..20}
nice -n 10 python3 -B verify.py "$dest" {2..20}
```

The recorded run used NumPy 2.5.4 and SciPy 1.18.1. The proposal step needs a few GB of memory at the largest size. It starts from the [previous centers](../localize/roots.log), pins the vacuum, solves for the other entries and refines the residual in fixed point. Iterative corrections improve the smaller of the two slope bounds. The third vector comes from solving with a positive source away from the vacuum. Floating-point differences may affect the proposed data and their SHA-256 digests. Check each new proposal with the second command, which uses only the Python standard library.

## File format and verification

Each file begins with four unsigned 128-bit little-endian integers $n,p,h,m$, followed by $w,y,z$ in that order, each with $2^n$ signed 128-bit little-endian integers. The first split of the recursive matrix corresponds to the least significant bit. The scale is $L=2^{96}$ and the cap is $M=2^{112}$.

The proposer applies the charge recursively. The separate integer checker computes each row by scanning the bits from low to high. Starting with sign $+1$ and coefficient $p$, at bit $j$ it adds their product times the entry with bit $j$ flipped. It then resets the coefficient to $p$. If bit $j$ is set, it reverses the sign and adds $2L$ to the coefficient. After the last bit it subtracts $L$ from the coefficient and uses the entry itself. This gives $(pG+LD_0)v$. All six applications, all scalar inequalities and all comparisons of vector entries in the checker use exact integers.
