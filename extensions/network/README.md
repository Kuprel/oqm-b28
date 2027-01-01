# Comparing two couplings at ten and eleven free bits

[Ten-bit theorem](LaneNetwork10B.lean) · [Eleven-bit theorem](LaneNetwork11B.lean) · [Proof of the checker](LaneNetwork.lean) · [Replay](records/replay.log)

For the one-pin signed ground value $s_n(t)=t\,\mathrm{signal}(t,n)$ the [comparison](LaneLarger.lean) gives

$$
  0.098 \le x < y \le 0.174 \quad\Longrightarrow\quad s_n(x)<s_n(y)
  \quad(n=10,11).
$$

Together with the [first seven cases](../conetest/README.md) and the [next two](../lane/README.md), this covers every positive size through eleven. Extending the statement to arbitrarily large cuts would imply a single transition. That step remains open.

## Exact witnesses

The matrix inequality is the [same comparison](../conetest/ConeTestCompare.lean) at independently chosen couplings. Each entry of $10^{10}X$ is $512$ times one unsigned three-byte integer. The candidate [reader](LaneRead.lean) reads these integers in little-endian order. For rows and columns, the first bit of the configuration is the most significant bit of the address in the file. The Lean definition produced is a tree of literal natural numbers. Kernel reduction checks every inequality.

| Free bits | Input | Entries | Minimum integer margin |
| ---: | --- | ---: | ---: |
| 10 | [rows10.bin](rows10.bin) | 1,048,576 | 7,142,400 |
| 11 | [rows11.bin](rows11.bin) | 4,194,304 | 6,609,920 |

The reported margins use the $10^{13}$ scale of the [integer checker](../conetest/ConeTestColumns.lean). The proof only needs strict positivity. The search minimized squared violations at the four choices of endpoints, subject to nonnegativity. Rounding to multiples of $512$ reduces storage. The input hashes in [check.py](check.py) identify the precise witnesses used for replay.

## How the simultaneous check works

As in the [packed product](../lane/LaneProduct.lean), a natural number represents a row of $2^n$ unsigned 64-bit digits. Put $h=2^{63}$. The two products and the scaled direction matrix are stored after adding $h$ at each digit.

1. [Transpose](LaneTurn.lean) one product by swapping row and column address bits. At each stage a [bit mask](LaneStripes.lean) selects alternating equal-sized blocks of digits. Lean proves the transposed digit identity at every index.
2. With $g$ the direction entry and $p,q$ the two product entries *before* the shift, form the [packed difference](LaneCompare.lean). At each digit the calculation is

$$
  (h+g)+(2^{64}-1)-(h+p)-(h+q)=h+g-1-p-q.
$$

3. The input check uses 39 bits per entry. The bound on the charge products gives $|g|,|p|,|q|\le 2.8\cdot 10^{18}$ for $n\le127$. Thus the difference is always in $[0,2^{64})$. The [high-bit test](LaneFlags.lean) passes precisely when $g>p+q$.
4. [Check all four endpoint pairs](LaneNetwork.lean). Taking the maximum separately in each position recovers the original certificate. The comparison then holds throughout the interval by affinity.

## Reproduction

The [axiom audit](LaneAudit.lean) covers 27 theorems. Independent replay checked 351 declarations across 34 modules. Three compiler-generated recursion helpers in the prerequisite library are outside replay. All theorem statements and the mathematical definitions were checked. The reader simply supplies candidates and cannot bypass the kernel proof of the inequalities.

Follow the [synthesis guide](../synthesis/README.md) through the zero interval at $0.098$ with the pinned Lean version. Run this from the repository root, with extra memory available for the eleven-bit proof.

~~~sh
nice -n 10 lake env python3 -B extensions/network/check.py
~~~

Use `--lake` to specify an alternate directory containing the prerequisite outputs.
