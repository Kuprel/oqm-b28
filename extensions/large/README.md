# First determinant roots through 2,255 sites

[Lean proof](Large047.lean) · [Axiom audit](../../verification/lean438/Large047.log) · [Exact arithmetic](../../verification/lean438/Large047Exact.log) · [Kernel replay](../../verification/lean438/Large047Replay.log)

Let $N=n+1$ and let $a_n$ be the least positive root of
$\det D_n(\varepsilon)$. The finite result is

$$
a_n>0.127662>0.12766>6/47 \qquad (1\le N\le2255).
$$

In particular the signed ground eigenvalue is negative at $0.12766$
for these sizes. The [fourth-order proof](../step/README.md) also
gives an explicit lower bound of $1/33000$ on the squared charge
through 2,242 sites. Here we exclude determinant roots on an entire
parameter interval, without needing that particular lower bound.

## Results at nearby parameters

Each row gives a strict lower bound on $a_n$ for all sizes up to the
indicated $N$. The coupling in the middle column is $1/(2+b)$.

| $b$ | Coupling | Sites |
| --- | --- | ---: |
| $63831/500000$ | $500000/1063831$ | 2,255 |
| $12767/100000$ | $100000/212767$ | 2,254 |
| $16/125$ | $125/266$ | 2,215 |
| $602/4699$ | $4699/10000$ | 2,200 |
| $13/100$ | $100/213$ | 1,890 |
| $62/469$ | $469/1000$ | 1,483 |
| $1/7$ | $7/15$ | 441 |

## Joining the intervals

The [uniform interval proof](../band/BandBracket.lean) gives
$a_n>0.078$ at every finite size. At a root $z$ and a unit kernel
vector $v$, the charge difference gives
$\|D_n(a)v\|^2=N(z-a)^2$. A certificate
$D_n(a)^2\succeq(h-d(N-7))I$ therefore excludes every root in
$[l,r]$ if

$$
N\max\{(l-a)^2,(r-a)^2\}<h-d(N-7).
$$

The [finite comparison lemma](../finite/Finite047.lean) advances a
strict lower bound from $l$ to $r$. We apply it to the following
intervals at $N=2255$ and use the [strict decrease of the first
roots](../../Kitaev/Cut/Roots.lean) for smaller sizes.

| Center | Covered interval | Data |
| --- | --- | --- |
| $0.078$ | $[0.078,0.085]$ | [W078](../credit/W078.json.gz) |
| $0.092$ | $[0.085,0.100]$ | [H092Tri](H092Tri.json.gz) |
| $0.104$ | $[0.100,0.109]$ | [H104Tri](H104Tri.json.gz) |
| $0.112$ | $[0.109,0.116]$ | [H112Tri](H112Tri.json.gz) |
| $0.118$ | $[0.116,0.122]$ | [H118Tri](H118Tri.json.gz) |
| $0.122$ | $[0.122,0.1245]$ | [H122Tri](H122Tri.json.gz) |
| $0.126$ | $[0.1245,0.127662]$ | [H126Tri](../scale/H126Tri.json.gz) |

The five new certificates use a 28-dimensional word space and a total of
1,703 matrix tests. The last row reuses the 451 checks at $0.126$.
For the smaller sizes in the first table we extend the right endpoint
of this last interval.

## A sufficient condition for the remaining lengths

The theorem named **strict_of_free_tail** in [Large047](Large047.lean)
uses only the parameter $e=6383/50000$. At each step from $n+1$ to
$n+2$ sites it suffices to show that

$$
\begin{pmatrix}
 D_n(e) & teI\\
 teI & -D_n(e)-2T_n
\end{pmatrix}
$$

has trivial kernel for all $0\le t\le1$ once $n+2\ge2256$.
Here $T_n$ flips the first bit. This condition would propagate the
negative sign to all lengths and imply $p\le50000/106383<0.47$.
The condition remains open. Absence of a kernel at $t=1$ alone would
leave the intermediate values of $t$ unchecked.

## Reproduce the checks

Build [scale](../scale/README.md#reproduce-the-checks) and
[band](../band/README.md#reproduce-the-checks) first. The largest
matrix check used 23.3 GiB in the recorded build. Run from B28.

~~~sh
python3 -B extensions/large/verify.py
lake env python3 -B extensions/large/check.py --jobs 2 --resume
lake env bash -ec '
  export LEAN_NAT_MAX_SIZE=268435456
  export LEAN_PATH=.lake/large/out:.lake/band/out:.lake/credit/out:.lake/scale/out:.lake/wide/out:.lake/long/out:.lake/finite/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
  while read -r module
  do
    lean --run checks/Replay.lean --module "$module"
  done < .lake/large/modules.txt
'
~~~
