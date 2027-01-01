# Determinants with independent fields through seven sites

[Production code](mdfull.cpp) · [Coefficient products](cross.cpp) · [Results](verification.log) · [Independent check](verify.py) · [Independent results](independent.log) · [Lean implication](../axes/README.md)

For $n=2,\ldots,6$ free bits, the signed charge with one field per site passes the [two degree tests](../axes/README.md). These are **external exact integer calculations**. Lean verifies the implication from the tests and the determinant identity. It has not checked the tables of coefficients. The finite cases give no uniform proof for unbounded $n$.

For all five sizes the test gives at most one positive root even if one multiplies the two endpoint variables $t^2$ and the interior variables $t(t+2)$ by arbitrary, independently chosen positive constants. In fact the constant term is negative and the coefficient of the highest power of $t$ is positive, so there is exactly one. This concerns the determinant of a cut chain. The periodic thermodynamic question remains open.

| Free bits $n$ | Sites | Terms | Negative terms | Last negative degree, either order | Tested in order 0 | Tested in order 1 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 3 | 10 | 2 | 1 | 0 | 0 |
| 3 | 4 | 70 | 4 | 2 | 2 | 0 |
| 4 | 5 | 1,287 | 36 | 4 | 84 | 0 |
| 5 | 6 | 74,613 | 453 | 7 | 11,365 | 2,036 |
| 6 | 7 | 15,380,937 | 15,667 | 14 | 3,106,192 | 763,339 |

The last two columns count all coefficients receiving at least one negative contribution in a cross product. Each finished strictly positive. The check includes **all** degree pairs through the last negative degree, even though the theorem only needs adjacent pairs. A zero count means that no coefficient of any such difference had a negative contribution.

## Squared site variables

Index the bits by $0,\ldots,n-1$. Write $Z_j$ for the diagonal sign of bit $j$ and $X_j$ for its flip, with $X_n=I$. Put $\gamma_j=(\prod_{i<j}Z_i)X_j$ and

$$
Q(g)=\sum_{j=0}^n g_j\gamma_j-\sum_{j=1}^n Z_{j-1}\gamma_j.
$$

With $g_0=g_n=t$ and $g_j=1+t$ in the interior this is the [cut charge](../../Kitaev/Cut/Cube.lean). Indeed, splitting on bit 0 gives off-diagonal blocks $tI$ and diagonal blocks $D_{n-1}(t)$ and $-D_{n-1}(t)-2T_{n-1}$.

The determinant is even in every field separately. For $g_0$ conjugate by $Z_0$, and for $g_n$ conjugate by $X_{n-1}$. For $0<i<n$ conjugate by $X_{i-1}\prod_{j=0}^{i}Z_j$ and then negate the whole matrix. The conjugation negates every $\gamma_j$ except $\gamma_i$, and negates every $Z_{j-1}\gamma_j$. The final negation leaves the determinant unchanged since the matrix dimension is even.

Consequently $\det Q(g)=P(x)$ with integer coefficients for

$$
x_0=g_0^2,\qquad x_n=g_n^2,\qquad x_i=g_i^2-1\quad(0<i<n).
$$

Its total degree is at most $D=2^{n-1}$. The variables become exactly $t^2$ at the two ends and $t(t+2)$ elsewhere. In the notation of the Lean proof, take $A_u=\max(P_u,0)$ and $B_u=\max(-P_u,0)$. The two orders are $d_0(u)=\sum_i u_i$ and $d_1(u)=d_0(u)+u_0+u_n$. The table has a negative constant and positive pure endpoint term of degree $D$ in $x_0$. The top part of total degree $D$ is $(\sum_i x_i)^D$, since the $\gamma_i$ are anticommuting involutions of trace zero and $D$ is even.

## Exact interpolation

[mdfull.cpp](mdfull.cpp) samples the simplex $a_i\ge0$, $\sum_i a_i\le D$, with integer fields $g_i=a_i+1$ internally and $g_i=a_i$ at the ends. There are $\binom{D+n+1}{n+1}$ samples. In the first-bit splitting let $H$ denote the shorter charge with fields $g_1,\ldots,g_n$ and $T$ its first flip. The diagonal blocks are $H-T$ and $-H-T$. Since the off-diagonal blocks are scalar and $D$ is even, the desired determinant is that of

$$
(H+T)(H-T)+a_0^2 I.
$$

One can interchange the block rows and eliminate $a_0 I$ to see this for $a_0\ne0$. Polynomial continuation covers $a_0=0$.

The nodes are $a_i^2$ at the ends and $a_i(a_i+2)$ in the interior. Both lists are strictly increasing and smaller than every prime used. Taking divided differences in each coordinate gives the coefficients in the product Newton basis. This works on the simplex because every smaller multi-index of a sample is available. The basis is triangular with the same set of leading indices. A second sweep expands it into ordinary monomials. The array index is the sum of $\binom{a_0+\cdots+a_i+i}{i+1}$ over the coordinates. This is the rank of the strictly increasing list of partial sums plus their zero-based positions, ordered by the largest differing entry.

On the complex unit torus $|x_i|=1$, the average squared row norm of $Q$ is $\sum_i |g_i|^2+n\le 3n$. The cross terms in $|g_i-Z_{i-1}|^2$ cancel on averaging over the rows, and distinct operators in the sum over sites have distinct destinations. Hadamard's bound and the arithmetic-geometric mean inequality give $|P|\le(3n)^D$. The same bound holds for every coefficient by integrating on the torus. The five distinct primes have product greater than $2\cdot18^{32}$, so centered mixed-radix digits recover each signed coefficient uniquely.

The modular elimination starts entries at a prime plus the small signed products and the scalar shift. The absolute contribution before elimination is bounded by $6^2\cdot34^2+32^2$. Successive updates add at most $32$ products smaller than $2^{58}$ each. The unsigned 64-bit accumulators suffice. The interpolation and mixed-radix updates reduce their products after each operation. The binary stream stores five signed 32-bit centered digits per coefficient in native byte order for immediate reuse on the same machine.

## Coefficient checks

[The second program](cross.cpp) first finds the last degree $m$ with a negative coefficient. It checks each layer through $m$ contains a negative term and that a positive term has larger degree. For $r>s$ it checks

$$
A_r B_s-A_s B_r
$$

by subtracting all products from $A_s B_r$ at their exponent sums, then adding the products of $A_r B_s$ until a coefficient is positive or the list ends. Further additions cannot make it negative. The total degree in the chosen order is $r+s$, so the first $n$ coordinates of an exponent sum determine the last. The program uses GMP integers. A separate diagnostic in the first program found no positive coefficient followed by a negative one along a single coordinate through any of these simplices.

[The independent program](verify.py) uses full integer matrices of size $2^n$, without the block determinant reduction. It compares every coefficient through five bits and recomputes every product there in a dictionary. For six bits it evaluates the recovered polynomial at three field lists and compares each value with a direct $64\times64$ determinant.

## Reproduction

Run in this directory with C++20, GMP development files, and a Python environment containing python-flint 0.9 for the independent check. The six-bit digit file uses 307,618,740 bytes. The optional extra argument `all` checks all degree pairs.

```sh
set -eu
work=$(mktemp -d)
nice -n 10 c++ -std=c++20 -O3 mdfull.cpp -o "$work/mdfull"
nice -n 10 c++ -std=c++20 -O3 cross.cpp -lgmp -o "$work/cross"
for n in 2 3 4 5 6
do
    nice -n 10 "$work/mdfull" "$n" "$work/digits$n.bin"
    nice -n 10 "$work/cross" "$n" "$work/digits$n.bin" all
done > "$work/result"
diff -u verification.log "$work/result"
nice -n 10 python3 -B verify.py "$work" 2 3 4 5 6 > "$work/independent"
diff -u independent.log "$work/independent"
```
