# The charge square through 755 sites

[One-page note](wide.pdf) · [Typst source](wide.typ) · [Lean proof](Wide047.lean) · [Exact checks](../../verification/lean438/Wide047Exact.log) · [Axiom audit](../../verification/lean438/Wide047.log) · [Kernel replay](../../verification/lean438/Wide047Replay.log)

Write $N=n+1$ for the site count and $D_n(b)$ for the
[signed charge](../../Kitaev/Cut/Cube.lean) on $n$ free bits, with
$b=1/\alpha-2$. The finite calculation proves two statements.

* For every $N\le755$ and $1/20\le b\le12767/100000$ we have
  $D_n(b)^2\succeq(b^3/16)I$.
* For every $N\le772$ the first positive root of $\det D_n(t)$ is
  greater than $12767/100000$.

These statements cover $b=6/47$ and $b=6383/50000$. The latter gives
$\alpha=50000/106383=0.469999906\ldots$. At this one parameter,
`strict_of_wide_tail` reduces the strict target $p<0.47$ to proving
the same cubic inequality for **every $N\ge756$**. The finite
calculations leave the limiting first zero $p$ undetermined.

## From eight bits to hundreds of sites

[H122A](H122A.json.gz) uses a window of eight bits and 140 levels of
compressed words. It has a fixed right boundary. In particular a
ramp with fractional weights at that end is unnecessary.
[Flat.lean](Flat.lean) proves the local inequalities telescope.
[RawH.lean](RawH.lean) converts the integer tests into hypotheses of
this argument. There are three matrix inequalities for the interior
and the two boundaries, then four at each level for the word step,
the left and right closures and the case of a short chain. In all
$3+4\cdot140=563$ tests give

$$
D_n(61/500)^2\succeq
\frac{2924004434567-3254761250(N-8)}{2^{44}}I
\qquad(N\ge8).
$$

To include $N=7$, write $A=D_6(3/25)$ and $B=D_6(61/500)$.
Positivity of $(A-(11/10)B)^2$ gives
$B^2\succeq (10/11)A^2-10(A-B)^2$. The [W120](../finite/W120.json.gz)
bound for $A^2$ then exceeds what is needed for this case.

All four rows below have the common form
$D_n(a)^2\succeq(h-d(N-7))I$ for $N\ge7$. The numerators of $h,d$
in the table have common denominator $2^{44}$.

| Input | Center $a$ | $2^{44}h$ | $2^{44}d$ | Interval of $b$ |
| --- | ---: | ---: | ---: | --- |
| [W072](../depth/W072.json.gz) | 0.072 | 8314150715392 | 1643843699 | $[0.050,0.094]$ |
| [W100K64](W100K64.json.gz) | 0.100 | 5174347809728 | 2677142199 | $[0.094,0.112]$ |
| [W110](../finite/W110.json.gz) | 0.110 | 4334853398448 | 4546022797 | $[0.112,0.117]$ |
| [H122A](H122A.json.gz) | 0.122 | 2927259195817 | 3254761250 | $[0.117,0.12767]$ |

For $A=D_n(a)$ and $B=D_n(b)$ the [charge difference](../interval/RootDistance.lean)
has square $N(a-b)^2 I$. As in the [537-site proof](../long/README.md),
expanding $(A-16B)^2$ gives

$$
B^2\succeq
\left(\frac{h-d(N-7)}{16}-\frac{N(b-a)^2}{15}\right)I.
$$

For each interval $[l,r]$ we bound $b^3$ by $r^3$ and $(b-a)^2$
by its maximum at the two endpoints. Taking $N=755$ suffices for
$7\le N\le755$. The smaller sizes use $(1-b)(1-Nb)\ge b^3/16$.
The verifier also checks that this last row of the table, with this
choice of square, falls short at 756 sites for $b=6383/50000$.
That calculation concerns the estimate. The true minimum eigenvalue
could be much larger.

## Excluding roots

Apply the bound for $A$ to a unit kernel vector of $D_n(t)$.
It forces $h+7d\le N((t-a)^2+d)$. The first root already exceeds
$0.07106$ by the [all-length estimate](../lift/README.md). Through
772 sites the first three rows exclude roots successively through
$0.094$, $0.112$ and $0.117$. Apply the fourth row from $0.117$
to the indicated endpoint, using the [decrease of the first root](../../Kitaev/Cut/Roots.lean)
to include smaller sizes.

| Coupling $\alpha$ | Excluded range of $t$ | Sites $N$ |
| --- | --- | ---: |
| $100000/212767$ | $(0,0.12767]$ | 772 |
| $125/266$ | $(0,0.128]$ | 758 |
| $100/213$ | $(0,0.130]$ | 673 |
| $469/1000$ | $(0,62/469]$ | 580 |
| $7/15$ | $(0,1/7]$ | 270 |

## Reproduce the checks

From the B28 root, use Python 3.10 or later for the independent
integer and rational checks. The script reads both new data files and
the previous certificates used to connect the intervals.

~~~sh
python3 -B extensions/wide/verify.py
~~~

After [building the 537-site proof](../long/README.md#reproduce-the-checks)
with Lean 4.38.0-rc2, build and replay the new modules. The largest
check uses a $256\times256$ matrix and took about 21 GiB in one
process. Limit the number of concurrent jobs on smaller machines.
The build script raises the kernel limit for the size of packed
natural numbers. The replay needs the same setting.

~~~sh
export LEAN_NUM_THREADS=1
lake env python3 -B extensions/wide/check.py --jobs 2 --resume
lake env bash -ec '
  export LEAN_NAT_MAX_SIZE=268435456
  export LEAN_PATH="$PWD/.lake/wide/out:$PWD/.lake/long/out:$PWD/.lake/finite/out:$PWD/.lake/lift/out:$PWD/.lake/depth/out:$PWD/.lake/count/out:$PWD/.lake/theorem1/out:$LEAN_PATH"
  while read -r module; do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/wide/modules.txt
'
~~~

To typeset the note with Typst 0.15, Lato and Libertinus Serif, run

~~~sh
typst compile --pdf-standard 1.5 extensions/wide/wide.typ
~~~
