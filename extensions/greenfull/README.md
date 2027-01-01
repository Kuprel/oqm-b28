# Inverse comparison on the full odd sector

[Integer checker](green.cpp) · [Full basis](full.log) · [Rotation classes](cyclic.log) · [General Lean implication](../greenrows/README.md)

The [rotation-class test](../green/README.md) suffices to compare the two lowest energies. Here we also check an entrywise statement in the **original basis of odd configurations**. For $3\le N\le11$ and all $0<\alpha<\beta<1/2$, the exact calculation gives

$$
(H_\alpha^{-1})_{xy}\le (H_\beta^{-1})_{xy}
$$

for every ordered pair $x,y$ in that basis, using the same scaled Hamiltonian and gauge as in the [row formula](../green/README.md). No summation over the rotations of $y$ is needed. The finite checks on this page use C++ and GMP. The existing [Lean theorem through twelve sites](../greendozen/README.md) concerns the energy comparison.

## Coefficient checks

In dimension $m$, write $Q(y)=y^2 I+yV+W$ with $y=N(1/\alpha-2)/2$. Construct $d$ of degree $2m$ and a matrix polynomial $U$ of degree $2m-2$. Starting at the leading degree, a trace proposes each scalar $d_i$. The recurrence sets

$$
U_{i-2}=d_i I - VU_{i-1}-WU_i
$$

with missing high terms zero. The final two matrices must vanish. This verifies $Q U=d I$ including degrees one and zero. The checker tests $d_i>0$ for $2\le i\le 2m$, $d_1=d_0=0$ and $U_j\ge0$ entrywise. The adjacent comparisons

$$
d_{j+1}U_j\ge d_j U_{j+1}\quad(2\le j<2m-2)
$$

then give the result by [coefficient comparison](../green/GreenRatio.lean). The vanishing denominator terms at the low end and vanishing numerator terms at the high end satisfy the remaining inequalities automatically.

For $N=11$ there are 1,024 basis vectors. The checker examines $2044\cdot1024^2=2{,}143{,}289{,}344$ comparisons, including both triangles and the diagonal. It first encloses the products using the leading 62 bits of each factor and exact integer shifts. Whenever that test is inconclusive it multiplies the full integers.

## Reproduction

Use a C++17 compiler with 128-bit integer support and GMP with 64-bit limbs. From this directory, negative arguments select the full basis. Positive arguments select rotation classes, with every row checked against its representative.

~~~sh
nice -n 10 g++ -O3 -Wall -Wextra -std=c++17 green.cpp -lgmp -o /tmp/b28-full
nice -n 10 /tmp/b28-full -3 -4 -5 -6 -7 -8 -9 -10 -11 | diff - full.log
nice -n 10 /tmp/b28-full 3 4 5 6 7 8 9 10 11 12 13 14 | diff - cyclic.log
~~~

The eleven-site full run took about seven hours and 3.1 GiB on the test machine.
