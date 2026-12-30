# Counting the positive roots at finite lengths

[Exact results](verification.log) · [Full matrix](rescale.cpp) · [Symmetry reduction](folded.cpp) · [Small independent check](factor.py)

For each $0\le n\le 16$, the polynomial $\det D_n(t)$ has precisely one positive real root, of multiplicity one. Here $n$ counts free bits, so the cut has $n+1$ sites. The case $n=0$ follows from $D_0(t)=t-1$. Each entry in the table encloses the unique root in an interval of width $10^{-12}$.

| Free bits $n$ | Cut sites | Lower, strict | Upper, inclusive | Calculation |
| ---: | ---: | ---: | ---: | --- |
| 1 | 2 | 0.707106781186 | 0.707106781187 | full |
| 2 | 3 | 0.577350269189 | 0.577350269190 | full and restricted |
| 3 | 4 | 0.502332797818 | 0.502332797819 | full |
| 4 | 5 | 0.452630897788 | 0.452630897789 | full and restricted |
| 5 | 6 | 0.416955642545 | 0.416955642546 | full |
| 6 | 7 | 0.389936593337 | 0.389936593338 | full and restricted |
| 7 | 8 | 0.368670619584 | 0.368670619585 | full |
| 8 | 9 | 0.351440238401 | 0.351440238402 | full and restricted |
| 9 | 10 | 0.337159685979 | 0.337159685980 | full |
| 10 | 11 | 0.325106516231 | 0.325106516232 | full and restricted |
| 11 | 12 | 0.314780051922 | 0.314780051923 | full |
| 12 | 13 | 0.305821594321 | 0.305821594322 | full and restricted |
| 13 | 14 | 0.297966966965 | 0.297966966966 | full |
| 14 | 15 | 0.291017013564 | 0.291017013565 | full and restricted |
| 15 | 16 | 0.284818563163 | 0.284818563164 | full |
| 16 | 17 | 0.279251753636 | 0.279251753637 | restricted |

The [root criterion](../roots/README.md) would prove a single transition if this conclusion held at arbitrarily large sizes. These calculations only cover the displayed sizes. The proof of the upper bound on the first zero uses a different argument.

## Determinants and recurrences

Let $D=D_n(0)$ and $C=\partial_t D_n(t)$. At $n=0$ these matrices are $[-1]$ and $[1]$. To add a bit take

$$
D' = \begin{pmatrix} D & 0 \\ 0 & -D-2T\end{pmatrix},
\qquad
C' = \begin{pmatrix} C & I \\ I & -C\end{pmatrix},
$$

where $T$ swaps the two halves and is the identity in dimension one. This is the [cut recursion](../../Kitaev/Cut/Cube.lean). Both matrices are symmetric and $C^2=(n+1)I$. Put $M=-CD$. In dimension $d=2^n$, for $n\ge1$, the polynomial

$$
q(t)=(n+1)^{-d/2}\det((n+1)tI-M)
$$

equals $\det(D+tC)$ up to a constant sign, since $C(D+tC)=(n+1)tI-M$. Its leading coefficient is $(n+1)^{d/2}$.

For each accepted odd prime, use the symmetric bilinear form $[v,w]=v^\top Cw$ over the prime field. The matrix $M$ is self-adjoint in this form because $CM=-(n+1)D$. Start with $v_{-1}=0$ and $v_0$ the vacuum basis vector. Use

$$
h_k=[v_k,v_k],\quad
a_k=-(n+1)v_k^\top D v_k/h_k,\quad
b_k=h_k/h_{k-1}\quad(k>0),
$$

$$
v_{k+1}=M v_k-a_k v_k-b_k v_{k-1}.
$$

At $k=0$ the last term vanishes. Reject the prime if any required $h_k$ vanishes. By induction the vectors are orthogonal. Indeed, moving $M$ to the other side kills all inner products with $v_j$ for $j<k-1$, and the two subtractions cancel the last two inner products. Thus $v_0,\ldots,v_{d-1}$ are a basis. The code also checks $v_d=0$. With $p_{-1}=0$, $p_0=1$ the recurrence

$$
p_{k+1}(X)=(X-a_k)p_k(X)-b_k p_{k-1}(X)
$$

gives $v_k=p_k(M)v_0$. No polynomial of degree less than $d$ annihilates $v_0$ except the zero polynomial, so $p_d$ is exactly the characteristic polynomial. The output rescales coefficient $j$ by $(n+1)^{j-d/2}$.

## Reduction at even sizes

Number the bits in physical order from the left, with bit zero the most significant bit of the integer index. Let $P_i(x)=(-1)^{\sum_{j<i}x_j}$ and define

$$
F_{xy}=2^{-n/2}(-1)^{\sum_{i+j<n}x_i y_j}.
$$

This convention is equivalent to $i+j\ge n-1$ when numbering bits from the right. The binary pairing is symmetric and nonsingular, so $F$ is a symmetric involution. Its trace is zero, since on the diagonal the exponent reduces to the sum of the first $n/2$ bits. Both charges commute with $F$. Indeed,

$$
(CF)_{xy}/F_{xy}=\sum_{i=0}^n P_i(x)P_{n-i}(y),
$$

$$
((C-D)F)_{xy}/F_{xy}
=P_n(x)+P_n(y)+\sum_{i=0}^{n-1}P_i(x)P_{n-1-i}(y),
$$

and both expressions are symmetric in $x,y$.

At any positive root the kernel of $D+tC$ is one-dimensional with a strictly positive generator $u$, by irreducibility and the nonpositive off-diagonal entries of its square. Since $(Fu)_0>0$, the kernel lies in the $+1$ subspace. Hence the determinant on that subspace has the same positive roots with the same multiplicities. For even $n$ this subspace is rational. Its intersection with the integer lattice has full rank there and is invariant under $C,D$, so its determinant polynomial still has integer coefficients.

Use $d=2^{n-1}$ and $v_0=2^{n/2}(I+F)e_0$. The computation takes place in the original coordinates, in the invariant $+1$ subspace. Its dimension modulo an odd prime remains $d$ since the projector $(I+F)/2$ has denominators that are powers of two and both complementary projectors have rank at most $d$ by their minors. Equivalently, the integral invariant lattice above is saturated and extends to a basis of the full lattice, so its reduction gives the same restricted determinant. For $k>0$ orthogonality allows the shortcut $h_k=[v_k,Mv_{k-1}]=-(n+1)v_k^\top Dv_{k-1}$.

## Exact recovery and isolation

For $|t|=1$ the mean squared row norm of $D+tC$ is at most $5n-2$. From the recursion the normalized traces of $D^2$, $C^2$ and $DC$ are $2n-1$, $n+1$ and $n-1$ for $n\ge1$. For example, $D$ is block diagonal in the newest bit, so $\operatorname{tr}(DT)=0$ for $n\ge1$, while $C$ has identity off-diagonal blocks and $\operatorname{tr}(CT)=2^n$. On restriction to half the dimension in an orthonormal basis the bound on the mean doubles. Hadamard's inequality followed by the arithmetic-geometric mean inequality therefore gives $|q(t)|\le B$ with

$$
B=(5n-2)^{d/2}\quad\text{or}\quad B=(2(5n-2))^{d/2}
$$

in the full and restricted calculations respectively. The Fourier coefficient formula on the unit circle bounds each coefficient by the same $B$. The program recovers all coefficients as centered integers modulo a product of distinct accepted primes greater than $2B$. Every modulus is tested by trial division and is larger than $n+1$ in the recorded runs.

Both programs use $p<2^{22}$ and bound the unreduced matrix operations by $(n+1)(2n+1)p\le 2^{31}-1$. The signed dot products are bounded by $2^n(2n+1)p^2\le 2^{63}-1$. Adding a multiple of $p$ before unsigned reduction makes the first term nonnegative, and at most two products of residues are then added. The reciprocal calculation uses the high half of a 128-bit product. Since $p$ is odd, $\lfloor(2^{64}-1)/p\rfloor=\lfloor 2^{64}/p\rfloor$. The resulting quotient estimate is at most one below the exact quotient, so one subtraction suffices.

The constant coefficient is negative and the leading coefficient positive. Ignoring zeros there is a single change of sign. Dividing by the power of $t$ at the first positive coefficient gives a strictly increasing function for $t>0$, with strictly positive derivative. This proves existence, uniqueness and simplicity. The Python drivers bisect using outward integer rounding in Horner's rule after scaling once by $2^{64}$. The log includes a digest of all integer coefficients, printed one per line in increasing order. This finite arithmetic is separate from the Lean proof of the implication at unbounded sizes.

## Reproduction

Use C++17 with OpenMP and 128-bit integer multiplication, GMP and Python 3.10 or later. The optional independent checks need NumPy and python-flint. From the project root run

~~~sh
cd extensions/krylov
nice -n 19 g++ -std=c++17 -O3 -fopenmp rescale.cpp -lgmp -o /tmp/b28-full
nice -n 19 g++ -std=c++17 -O3 -fopenmp folded.cpp -lgmp -o /tmp/b28-half
export OMP_NUM_THREADS=2
nice -n 19 python3 -B rescale.py /tmp/b28-full 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15
nice -n 19 python3 -B folded.py /tmp/b28-half 2 4 6 8 10 12 14 16
~~~

The largest computations take hours. To compare every coefficient at the smaller sizes with independent characteristic polynomials run

~~~sh
nice -n 19 python3 -B rescale.py /tmp/b28-full 1 2 3 4 5 6 7 8 9 10 --compare ../roots
nice -n 19 python3 -B folded.py /tmp/b28-half 2 4 6 8 10 --compare .
~~~

The independent calculation uses the [original cut rows](../roots/finite.py). For the restriction, [factor.py](factor.py) constructs a basis from characters on half the bits. It checks the character equation, orthogonality and the two charge actions on all columns before computing the characteristic polynomial with FLINT. The recorded checks are in [comparison.log](comparison.log).
