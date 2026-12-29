# First determinant roots and lower bounds on the squared cut charge

[Lean proof](Cut138.lean) · [Certificate](H138Tri.json.gz) · [Exact checker](verify.py) · [Arithmetic record](../../verification/lean438/Cut138Exact.log) · [Axiom audit](../../verification/lean438/Cut138.log) · [Kernel replay](../../verification/lean438/Cut138Replay.log)

For $N=n+1\le503$, the first positive root of $\det D_n(\varepsilon)$ exceeds $0.1483937$. Consequently the signed ground eigenvalue is strictly negative and the charge is nonsingular for every

$$
\frac{10000000}{21483937}\le\alpha<\frac12.
$$

Rounding the lower endpoint upward gives $0.46546403483$. Through 1,024 sites the corresponding sufficient cutoff is $0.46712273417$. These finite results exclude any earlier positive root up to the indicated thresholds. The infinite-chain density requires a separate argument.

## Size dependence

Let $a_n$ be the first positive root. Each row gives $a_n>b$ for every chain through the specified size. The last column gives the inclusive lower endpoint for $\alpha$ because $\varepsilon=1/\alpha-2$.

| Sites | $b$ | $1/(2+b)$ |
|---:|---:|---:|
| 1,042 | $\frac{35111}{250000}$ | $\frac{250000}{535111}$ |
| 1,024 | $\frac{28153}{200000}$ | $\frac{200000}{428153}$ |
| 1,000 | $\frac{70579}{500000}$ | $\frac{500000}{1070579}$ |
| 960 | $\frac{35439}{250000}$ | $\frac{250000}{535439}$ |
| 900 | $\frac{71291}{500000}$ | $\frac{500000}{1071291}$ |
| 879 | $\frac{1}{7}$ | $\frac{7}{15}$ |
| 800 | $\frac{143897}{1000000}$ | $\frac{1000000}{2143897}$ |
| 750 | $\frac{144561}{1000000}$ | $\frac{1000000}{2144561}$ |
| 700 | $\frac{29049}{200000}$ | $\frac{200000}{429049}$ |
| 600 | $\frac{5869}{40000}$ | $\frac{40000}{85869}$ |
| 512 | $\frac{296451}{2000000}$ | $\frac{2000000}{4296451}$ |
| 505 | $\frac{37089}{250000}$ | $\frac{250000}{537089}$ |
| 503 | $\frac{1483937}{10000000}$ | $\frac{10000000}{21483937}$ |
| 500 | $\frac{2969}{20000}$ | $\frac{20000}{42969}$ |
| 425 | $\frac{3}{20}$ | $\frac{20}{43}$ |
| 400 | $\frac{14}{93}$ | $\frac{93}{200}$ |

## Proof

The [earlier certificate](../nine/README.md) excludes roots up to $0.135566$ for 1,042 sites. The new certificate has 128 levels. At $a=0.138$ it gives, for $N\ge7$,

$$
D_n(a)^2\succeq (h-(N-7)d)I,\qquad
h=\frac{1734847358003}{2^{44}},\quad
d=\frac{1570388537}{2^{44}}.
$$

At any determinant root $b$, applying the affine charge identity to a unit null vector gives $N(b-a)^2\ge h-(N-7)d$. The opposite strict inequality holds at $0.135566$ and at the listed endpoint, hence also between them. The first root decreases strictly with $n$, so checking the largest size in each row suffices.

For $|b-a|\le w$, completing the square at scale $t>1$ gives $D_n(b)^2\succeq c I$ provided

$$
t(t-1)c+tNw^2\le (t-1)(h-(N-7)d).
$$

The proof handles $N<7$ by the short-chain estimate. Selected verified bounds follow. Both endpoints of every interval are included.

| Sites | Interval in $\varepsilon$ | $c$ |
|---:|---:|---:|
| 503 | $[0.1276063,0.1483937]$ | $1.9\cdot10^{-16}$ |
| 503 | $[0.12761,0.14839]$ | $6.88\cdot10^{-9}$ |
| 503 | $[0.13007,0.14593]$ | $0.00305$ |
| 503 | $[0.136,0.14]$ | $0.035438$ |
| 512 | $[0.12778,0.14822]$ | $1.55\cdot10^{-8}$ |
| 750 | $[233/1750,1/7]$ | $0.002178$ |
| 879 | $[233/1750,1/7]$ | $1.67\cdot10^{-8}$ |
| 1,024 | $[0.136,0.14]$ | $0.000599$ |
| 1,042 | $[0.136,0.14]$ | $0.000205$ |

## Reproduce the checks

The exact checker independently verifies the earlier inputs and 515 new matrix tests. For Lean, first build the [nine-site proof](../nine/README.md#reproduce-the-checks) and its dependencies. Run the following commands from the B28 root. The largest single Lean build process used 22.1 GiB.

~~~sh
nice -n 19 python3 -B extensions/cut138/verify.py
nice -n 19 lake env python3 -B extensions/cut138/check.py --jobs 1 --resume
nice -n 19 lake env bash -ec '
  export LEAN_NAT_MAX_SIZE=1073741824
  export LEAN_PATH=.lake/cut138/out:.lake/nine/out:.lake/large/out:.lake/step/out:.lake/band/out:.lake/credit/out:.lake/scale/out:.lake/wide/out:.lake/long/out:.lake/finite/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/cut138/modules.txt
'
~~~

The build audited 30 theorems for axioms. The kernel replay checked 1,630 declarations in 41 modules. Regenerating the 41 inputs in a fresh directory produced identical sources.
