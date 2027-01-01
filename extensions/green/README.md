# A finite comparison by coefficients of the inverse

[Real ground state](GreenRing.lean) · [Comparison](GreenOrder.lean) · [Adjacent coefficients](GreenRatio.lean) · [Density criterion](GreenCheck.lean) · [Integer calculation](coefficients.cpp)

For the ring with $N\ge3$ sites put $\lambda_N(\alpha)=2E_N(\alpha)/\alpha^2$. The following inequality holds on every ring tested here, for **all real** $0<\alpha<\beta<1/2$.

$$
\lambda_N(\beta)\le\lambda_N(\alpha).
$$

The [exact checks](verification.log) cover $3\le N\le 16$. These sizes suffice for finite examples only. If the inequality holds for an unbounded set of sizes then $e(\alpha)/\alpha^2$ is nonincreasing, by the existence of the density. This would imply a single transition. The energy inequality at unbounded sizes remains open. The [Green comparison](../greenlimit/README.md) and the [compressed coefficient test](../rowslimit/README.md) both fail for every $N\ge10^{130}$.

## Reduction

Work in the gauge and odd sector of the [single-occupation formula](../single/README.md). Denote the real matrix of the Hamiltonian in that sector, scaled by $2/\alpha^2$, by $H_\alpha$. Its lowest eigenvalue is $\lambda_N(\alpha)>0$, with a nonnegative eigenvector $u_\alpha$ strictly positive at the chosen singleton. These facts follow from the [periodic sign rule](../../Kitaev/PeriodicRows.lean) and the [finite doublet theorem](../../Kitaev/PeriodicDoublet.lean).

Let $P$ be a fixed symmetric entrywise nonnegative matrix with a positive diagonal entry at that singleton. Suppose $G_\alpha$ is symmetric and $G_\alpha H_\alpha=P$. Then $G_\alpha u_\alpha=P u_\alpha/\lambda_N(\alpha)$. If $G_\alpha\le C G_\beta$ entrywise, pairing with $u_\alpha,u_\beta$ gives

$$
\frac{u_\alpha^\top P u_\beta}{\lambda_N(\alpha)}
\le C\frac{u_\alpha^\top P u_\beta}{\lambda_N(\beta)} .
$$

The numerator is strictly positive, so $\lambda_N(\beta)\le C\lambda_N(\alpha)$. A constant independent of size is sufficient for the question about the zero set. We use $C=1$ and the projection onto vectors constant on rotation orbits. No choice of a rotation-invariant eigenvector is needed.

## The integer calculation

Write occupied sites as ones, $y=N(1/\alpha-2)/2$, and let $x$ be an odd bit string of weight $k$. Write $T_j$ for the flip of sites $j+1,j+2$ with indices modulo $N$. The [row formula](../../Kitaev/PeriodicRows.lean) gives

$$
\begin{aligned}
(N/4)H_\alpha &= y^2 I+yV+W,\\
(Vf)(x) &= 2k f(x)-\sum_j f(T_j x),\\
(Wf)(x) &= N\sum_j x_j\big(f(x)-f(T_jx)\big).
\end{aligned}
$$

Each row is unchanged under a joint rotation of the two indices. Evaluate on functions constant on orbits and use the resulting $m$ by $m$ matrices. With orbit sizes $r_i$ they are self-adjoint for the weighted inner product with weights $r_i$.

Put $d=2m$. The program computes a scalar polynomial $c$ of degree $d$ and a matrix polynomial $F$ of degree at most $d-2$. It checks every coefficient of

$$
(y^2 I+yV+W)F(y)=c(y) I.
$$

To do so, start with $F_d=F_{d-1}=0$ and $c_d=1$. In descending order set $F_{j-2}=c_jI-V F_{j-1}-W F_j$. For $j<d$, use $(d-j)c_j=\operatorname{tr}(V F_{j-1}+2W F_j)$ to propose the coefficients, checking exact divisibility. At $j=1,0$ check that the two remaining matrices vanish. This proves the identity without any need to identify $c$ with the determinant.

The code checks $c_0=c_1=0$ and $c_j>0$ for $2\le j\le d$. Every $F_j$ is entrywise nonnegative and $r_i(F_j)_{i\ell}=r_\ell(F_j)_{\ell i}$. Lifting to the original odd basis gives a symmetric matrix with entry

$$
G_\alpha(x,z)=\frac{N}{4r_\ell}\frac{F(y)_{i\ell}}{c(y)}
\quad (x\text{ in orbit }i,\ z\text{ in orbit }\ell).
$$

The identity above yields $H_\alpha G_\alpha=P$. Transposition gives the required order of the two factors. To use the full bit basis in Lean, extend the source and numerator by zero outside the odd sector.

### The calculation at 16 sites

The [second program](powers.cpp) takes advantage of the equal orbit lengths at powers of two. An odd word cannot consist of an even number of copies of a shorter word. At $N=16$ all $32{,}768$ odd words therefore have orbits of size 16. The quotient has $2{,}048$ rows, and $V$ and $W$ are symmetric in the ordinary coordinates.

For $j\ge 2$ it suffices to compute one triangle of $F_{j-2}$. Indeed, for a formal variable $z$ the inverse of $I+zV+z^2W$ is the sum of the powers of $-zV-z^2W$. Each power is symmetric, and each coefficient is a finite sum. Multiplying this inverse by the scalar polynomial $z^dc(1/z)$ preserves symmetry. Its successive coefficients are exactly those given by the recurrence starting at $j=d$. The program checks the two final zero residuals in both triangles. It also checks that the orbit lengths agree. The separate runs at four and eight sites give the same comparison counts as the first program.

## Checking the whole range of couplings

For each entry of $F$ write $a_j$ for its coefficient. Check $a_j c_{j+1}\ge a_{j+1}c_j$ at every adjacent pair, using symmetry to test one triangle. The final comparison is automatic because $a_{d-1}=a_d=0$. By iteration $a_i c_j\ge a_j c_i$ for every $i<j$. The two initial zero coefficients of $c$ only require $a_i\ge0$. For $0<x<y$ the cross-multiplied difference of quotients is

$$
\sum_{i<j} (a_i c_j-a_j c_i)(x^i y^j-y^i x^j)\ge0.
$$

The calculation uses only nonnegative integers here. To shorten product comparisons, enclose each factor $z$ between $h2^s$ and $(h+1)2^s$ by retaining up to 30 leading bits $h$. When the two product exponents differ by at most three, the rescaled upper and lower products each fit in 64 bits, since $2^{60}2^3<2^{64}$. We accept an inequality if its left lower bound reaches its right upper bound, or if the right product is zero. Otherwise, apart from the trivial zero left product, the program multiplies exactly with GMP. The 10,148,282,301 adjacent comparisons across the 14 sizes all passed.

Consequently the quotient decreases weakly as a function of the polynomial argument. This argument decreases with the physical coupling $\alpha$, as required for $G_\alpha\le G_\beta$. [GreenPolynomial.lean](GreenPolynomial.lean) gives a separate sufficient condition using coefficients of $f c'-f' c$.

## Reproduction and scope

The integer program needs a C++17 compiler and GMP. The second program also uses OpenMP. From the project root with the base Lean modules built, run

~~~sh
nice -n 19 c++ -O3 -std=c++17 extensions/green/coefficients.cpp -lgmp -o /tmp/b28-green
nice -n 19 /tmp/b28-green 3 4 5 6 7 8 9 10 11 12 13 14 15
nice -n 19 c++ -O3 -std=c++17 -fopenmp extensions/green/powers.cpp -lgmp -o /tmp/b28-powers
OMP_NUM_THREADS=9 OMP_WAIT_POLICY=PASSIVE nice -n 19 /tmp/b28-powers 4 8 16
nice -n 19 lake env python3 -B extensions/green/check.py
~~~

The second run took 18,608 seconds and used 27.65 GiB of peak resident memory. The [Lean replay](../../verification/lean438/Green.log) covers 286 declarations across ten modules, including the five prerequisites from the single-occupation argument. The [axiom audit](GreenAudit.lean) tests 34 additional statements. Lean verifies the real comparison, the ratio argument and the implications for the density, under the stated hypotheses. The finite calculation, lifting the quotient matrices and identifying the integer rows with the scaled Hamiltonian are separate from the Lean proof. None of the finite coefficient tests is used in the quantitative upper bound.
