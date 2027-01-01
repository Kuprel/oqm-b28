# Conditional signs at cut roots through 26 sites

[Run log](intervals.log) · [Integer calculation](sector.cpp) · [Reproduction script](check.py) · [Root enclosures](../cutbarrier/README.md)

These are external integer checks on $2\le n\le25$ free bits, or 3 to 26 sites. They use the unique positive root of the signed cut $D_n(t)$ and the positive unit vector $u$ in its kernel. They complement the Lean proofs for the [local slopes](../risebits/README.md) and the [23-site sign reversal](../tailnegative/README.md). They do not prove a sign at unbounded sizes.

## What changes when a bit is left free

Let $P_i=Z_0\cdots Z_{i-1}$ and $\gamma_i=P_iX_i$, where $X_j=I$ for $j\ge n$ and $Z_{-1}=I$. The [partial charge](../frontmirror/README.md) is $A_i=\sum_{j=0}^i(1+t-Z_{j-1})\gamma_j$. For $i<n$ fix all bits strictly after $i$ to a word $z$ and write $u_z$ for the restriction. Define

$$
 a_i(z)=\frac{u_z^\top A_i u_z}{u_z^\top u_z}.
$$

At $n=25$ exactly 399,192 of the 33,554,431 values are negative. Summing numerator and denominator over **both** choices for bit $i+1$ before dividing gives a lower bound of $0.004150$ for every remaining choice of $i<n-1$ and tail. With no bits fixed, all $u^\top A_i u$ for $i<n$ are at least $0.024478$. These are statements about this finite cut.

The numerator on a node of the binary tree of suffixes is the sum of the two child numerators plus $2t S_i(z)-4 E_i(z)$, where

$$
 S_i(z)=\sum_{x\in\{0,1\}^i}(-1)^{|x|}u(x,0,z)u(x,1,z),\qquad
 E_i(z)=-\sum_{x:\,x_{i-1}=1}(-1)^{|x|}u(x,0,z)u(x,1,z).
$$

Use $E_0=0$ and zero numerators at the leaves. The recursion follows by expanding $(t+2p_{i-1})\gamma_i$ with $p_j=(I-Z_j)/2$. The sign of $E_i$ agrees with the [occupied branch test](../markedoverlap/README.md). At the terminal site $i=n$ use signed squares in place of products.

## Reading each row

The columns are integers. Except where a different unit is given, bounds are in millionths, rounded outwards.

| Column | Meaning |
| --- | --- |
| 1 | Free bits $n$ |
| 2–3 | Number $2^n-1$ of tests for $S_i$ and a lower bound on the smallest ratio to the unsigned sum, in percent |
| 4 | Lower bound on every $w_i=u^\top\gamma_i u$, including $i=n$ |
| 5 | Lower bound on $b_i-b_{n-1-i}$ for $2i+1<n$ in the [bond moment](../bondmoment/README.md), with $-1$ for the omitted case $n=2$ |
| 6–7 | Number $2^{n-1}$ of occupied tests, including the signed square, and a lower bound on the smallest ratio to the unsigned sum, in thousandths |
| 8–9 | Lower bound on the [constant mass](../kink/README.md) $K$ and upper bound on $d/(1+d)$ with $d=(n+1)t^2$ |
| 10 | Lower bound on all [bond expectations](../weakbond/README.md) $u^\top P_i X_{i+1}u$, $i<n$ |
| 11–12 | Lower bounds on $a_i(z)$ and on the unrestricted $u^\top A_i u$ |
| 13 | Exact number of negative $a_i(z)$, with both signs checked by strict interval inequalities |
| 14 | Lower bound with bit $i+1$ left free for $i<n-1$ |

For the bond expectation at $i-1$ use $w_i+4\sum_z E_i(z)$ if $i<n$, and $w_n+2 E_n$ at the end. To bound $K$, sum the lower endpoints on each first-occupation class, round its average down to an integer and multiply the squared result by the class size. Include the vacuum separately. For the threshold use $t=u(0)/(u(0)+\sum_j u(2^j))$ from the vacuum row.

## One rotation per bond

The independent [partial Walsh calculation](basis.cpp) checks the [rotation criterion](../partialbasis/README.md). Run the same script with the extra argument `--basis`. In its [log](basis.log) each line gives $n$, the bond $i$, then four integers $A,B,L,U$ in millionths. For every pair $(q_j,r_j)$ at that bond the program proves

$
 q_j>0,\qquad -A/10^6<r_j/q_j<B/10^6,\qquad
 L/10^6\le s=r_0/q_0\le U/10^6 .
$

Here the subscript $0$ denotes the empty configuration of both arms. In all 324 cases $0<A<L$ and $BU<10^{12}$, so this explicit $s$ works for every pair.

For the unnormalized Walsh transform on the first $i+1$ bits in the original bit order, $q_j$ uses address $(x,0,y)$ and $r_j$ uses $(\bar x,1,y)$. Complementing the first $i$ bits of the second address accounts for the parity in the junction convention. The program adds all coordinate error radii for a common absolute error after any partial transform. The sum of the upper endpoints is checked to be below $2^{126}$. It rounds absolute upper bounds up and positive lower bounds down in units of $2^{65}$ before comparing ratios by cross multiplication. This part is an external integer calculation.

## Exact inputs and reproduction

Each verified box has a common amplitude scale. Round its endpoints $w_x\pm z_x$ outwards in units of $2^{65}$ and the parameter endpoints outwards in units of $2^{-40}$. The program checks that the integer amplitudes lie between 0 and $2^{47}$. The sum of the squared upper endpoints is at most $2^{119}$. Splitting the multiplication by a parameter numerator into quotient and remainder avoids a large intermediate product. Even the sum over 25 levels of absolute contributions to a partial charge is bounded by 75 times the squared mass plus $2^{26}$ for rounding. The checker uses signed 128-bit integers with the undefined-behavior sanitizer enabled.

Run from the repository root with Python, NumPy, SciPy and a C++17 compiler that supports 128-bit integers. A full regeneration needs the resources of the [26-site root calculation](../cutreach/README.md).

~~~sh
nice -n 10 python3 -B extensions/momentcheck/check.py
~~~

Optional size arguments select individual values of $n$. By default the script generates and verifies the boxes with the original scripts. Floating-point proposals may vary. For the recorded run, `--data DIR` reused the verified data after matching the SHA-256 digest of each complete box, including the unused middle vector, to the [small cases](../cutdata/verification.log) or the corresponding root replay log. Under that directory use `cutdata/box/cutN.bin` through $n=20$ and the three files `cutN-{w,y,z}.bin` in `cutnext`, `cutplus`, `cutstep`, `cutmore` and `cutreach` respectively for $n=21,\dots,25$. Replace N by the number of free bits.
