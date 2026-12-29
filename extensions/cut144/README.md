# First determinant roots and lower bounds on the squared cut charge

[Lean proof](Cut144.lean) · [Certificate](H144Tri.json.gz) · [Exact checker](verify.py) · [Arithmetic record](../../verification/lean438/Cut144Exact.log) · [Axiom audit](../../verification/lean438/Cut144.log) · [Kernel replay](../../verification/lean438/Cut144Replay.log)

For $N=n+1\le503$, the first positive root of $\det D_n(\varepsilon)$ exceeds $0.15073313$. Consequently the signed ground eigenvalue is strictly negative and the charge is nonsingular for every

$$
\frac{100000000}{215073313}\le\alpha<\frac12.
$$

Rounding the lower endpoint upward gives $0.46495773281$. Through 511 sites the corresponding sufficient cutoff is $0.46499637706$. These finite results exclude any earlier positive root up to the indicated thresholds. The infinite-chain density requires a separate argument.

## Size dependence

Let $a_n$ be the first positive root. Each row gives $a_n>b$ for every chain through the specified size. The last column gives the inclusive lower endpoint for $\alpha$ because $\varepsilon=1/\alpha-2$.

| Sites | $b$ | $1/(2+b)$ |
|---:|---:|---:|
| 700 | $\frac{14562503}{100000000}$ | $\frac{100000000}{214562503}$ |
| 675 | $\frac{7329211}{50000000}$ | $\frac{50000000}{107329211}$ |
| 650 | $\frac{14732057}{100000000}$ | $\frac{100000000}{214732057}$ |
| 640 | $\frac{1844827}{12500000}$ | $\frac{12500000}{26844827}$ |
| 625 | $\frac{14796511}{100000000}$ | $\frac{100000000}{214796511}$ |
| 610 | $\frac{14832717}{100000000}$ | $\frac{100000000}{214832717}$ |
| 600 | $\frac{3714043}{25000000}$ | $\frac{25000000}{53714043}$ |
| 580 | $\frac{1862743}{12500000}$ | $\frac{12500000}{26862743}$ |
| 560 | $\frac{59787}{400000}$ | $\frac{400000}{859787}$ |
| 550 | $\frac{3742239}{25000000}$ | $\frac{25000000}{53742239}$ |
| 525 | $\frac{15024323}{100000000}$ | $\frac{100000000}{215024323}$ |
| 520 | $\frac{15035417}{100000000}$ | $\frac{100000000}{215035417}$ |
| 512 | $\frac{1505321}{10000000}$ | $\frac{10000000}{21505321}$ |
| 511 | $\frac{15055439}{100000000}$ | $\frac{100000000}{215055439}$ |
| 510 | $\frac{15057669}{100000000}$ | $\frac{100000000}{215057669}$ |
| 505 | $\frac{15068837}{100000000}$ | $\frac{100000000}{215068837}$ |
| 503 | $\frac{15073313}{100000000}$ | $\frac{100000000}{215073313}$ |
| 501 | $\frac{3015559}{20000000}$ | $\frac{20000000}{43015559}$ |
| 500 | $\frac{15080039}{100000000}$ | $\frac{100000000}{215080039}$ |
| 490 | $\frac{7551283}{50000000}$ | $\frac{50000000}{107551283}$ |
| 480 | $\frac{1890661}{12500000}$ | $\frac{12500000}{26890661}$ |
| 450 | $\frac{15195001}{100000000}$ | $\frac{100000000}{215195001}$ |
| 425 | $\frac{15255439}{100000000}$ | $\frac{100000000}{215255439}$ |
| 400 | $\frac{15318691}{100000000}$ | $\frac{100000000}{215318691}$ |
| 375 | $\frac{15385481}{100000000}$ | $\frac{100000000}{215385481}$ |
| 350 | $\frac{966041}{6250000}$ | $\frac{6250000}{13466041}$ |
| 325 | $\frac{388331}{2500000}$ | $\frac{2500000}{5388331}$ |
| 300 | $\frac{15616509}{100000000}$ | $\frac{100000000}{215616509}$ |

## Proof

The [earlier certificate](../cut138/README.md) excludes roots up to $0.144561$ for 750 sites. The new certificate has 128 levels. At $a=0.144$ it gives, for $N\ge7$,

$$
D_n(a)^2\succeq (h-(N-7)d)I,\qquad
h=\frac{1329327175219}{2^{44}},\quad
d=\frac{1871295527}{2^{44}}.
$$

At any determinant root $b$, applying the affine charge identity to a unit null vector gives $N(b-a)^2\ge h-(N-7)d$. The previous 750-site result puts $a$ strictly below the first root. The opposite strict inequality holds at the listed endpoint and hence also between $a$ and that endpoint. The first root decreases strictly with $n$, so checking the largest size in each row suffices.

For $|b-a|\le w$, completing the square at scale $t>1$ gives $D_n(b)^2\succeq c I$ provided

$$
t(t-1)c+tNw^2\le (t-1)(h-(N-7)d).
$$

The proof handles $N<7$ by the short-chain estimate. Selected verified bounds follow. Both endpoints of every interval are included.

| Sites | Interval in $\varepsilon$ | $c$ |
|---:|---:|---:|
| 503 | $[0.13726687,0.15073313]$ | $1.945\cdot10^{-14}$ |
| 503 | $[0.13727,0.15073]$ | $4.947\cdot10^{-9}$ |
| 503 | $[0.142,0.146]$ | $0.01126$ |
| 512 | $[0.142,0.146]$ | $0.01051$ |
| 600 | $[0.142,0.146]$ | $0.003937$ |
| 503 | $[1598/11625,14/93]$ | $1.922\cdot10^{-5}$ |
| 400 | $[0.141,0.147]$ | $0.01531$ |

At $\alpha=0.465$, the corresponding $\varepsilon$ is $14/93$. The penultimate row gives the lower bound $1.922\cdot10^{-5}I$ through 503 sites. The [sign theorem](Cut144.lean) gives negativity and invertibility through 511 sites at this coupling.

## Reproduce the checks

The exact checker independently verifies the earlier inputs and 515 new matrix tests. For Lean, first build the [proof at $0.138$](../cut138/README.md#reproduce-the-checks) and its dependencies. Run the following commands from the B28 root. The largest single Lean build process used 22.2 GiB.

~~~sh
nice -n 19 python3 -B extensions/cut144/verify.py
nice -n 19 lake env python3 -B extensions/cut144/check.py --jobs 1 --resume
nice -n 19 lake env bash -ec '
  export LEAN_NAT_MAX_SIZE=1073741824
  export LEAN_PATH=.lake/cut144/out:.lake/cut138/out:.lake/nine/out:.lake/large/out:.lake/step/out:.lake/band/out:.lake/credit/out:.lake/scale/out:.lake/wide/out:.lake/long/out:.lake/finite/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/cut144/modules.txt
'
~~~

The build audited 41 theorems for axioms. The kernel replay checked 1,652 declarations in 41 modules. Regenerating the 41 inputs in a fresh directory produced identical sources.
