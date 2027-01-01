# How many rows must fail if energy returns?

[Remove a mark](BoxRiseRemove.lean) · [Multiply the losses](BoxRiseJump.lean) · [Energy estimate](BoxRiseEnergy.lean) · [Local witnesses](BoxRiseWitness.lean) · [Single transition criterion](BoxRiseSparse.lean) · [Replay](records/replay.log)

On a ring of $N=n+3$ sites put $L=2N^2$ and $m=\lfloor2(L+1)/25\rfloor$. Use the [odd paths with two directions](../duo/README.md) of length $L$, summed over both endpoints. Let $c_{ij}$ count paths with $i$ forward marks and $j$ reverse marks. Write $B_N$ for the number of indices $0\le i<m$ for which **at least one** $0\le j\le i$ satisfies

$$
 c_{ij} c_{i+1,j+1} > c_{i+1,j} c_{i,j+1}.
$$

Suppose $23/50\le\alpha\le\beta\le1/2$ and $e(\alpha)=0$, where $e$ is the thermodynamic ground energy density. [Lean proves](BoxRiseSparse.lean) for **every** ring

$$
 Ne(\beta)\ge26\quad\Longrightarrow\quad
 B_N>\frac{N^2 e(\beta)}{\log(4N^2)} .
$$

Each exceptional row counts once, even if it contains many failed comparisons. Thus finding an unbounded sequence with $B_N=o(N^2/\log N)$ suffices for a single transition. This allows violations of the [earlier criterion](../boxes/README.md). The asymptotic hypothesis remains open. The known [first zero](../synthesis/B28Verified.lean) is above $23/50$.

## Proof

Write $b_N$ for the number of strict increases in

$$
 \frac{c_{ii}}{\binom Li^2},\quad 0\le i\le m .
$$

1. If row $i$ has no failure in columns $0$ through $i$, multiply its adjacent comparisons from column zero to columns $i$ and $i+1$. The [axis counts](../boxes/BoxesAxis.lean) are proportional to binomial coefficients. Symmetry $c_{ij}=c_{ji}$ now gives a nonincrease at $i$. This proves $b_N\le B_N$.
2. Let $C_k$ be the generating polynomial in the two mark variables for paths of length $k$. [Peeling off one step](BoxRiseStep.lean) gives $C_{k+1}=N(1+y)C_k+xD_k$, where $0\le D_k\le 2NC_k$ coefficientwise. The extra weight at each configuration counts at most two choices per site. Induction on $k$ bounds the cost of removing one forward mark by $2k$. Interchanging the marks gives the same estimate in the opposite direction.
3. Consequently each increase has factor at most $(2L)^2$ since the binomial coefficients increase throughout this window. Transferring the [balanced count test](../boxes/BoxesPass.lean) from $\alpha$ to $\beta$ costs at most $F=(2L)^{2b_N}$. The [mass estimate](BoxRiseMass.lean) keeps $F$ explicit. Taking natural logarithms yields

$$
 4N^2 e(\beta)<51N+2 b_N\log(4N^2).
$$

When $Ne(\beta)\ge26$, this forces the claimed lower bound even with $b_N$ in place of $B_N$. [The final theorem](BoxRiseSparse.lean) uses the equivalent smallness condition that for every $d>0$ there are arbitrarily large $N$ with $B_N\log(4N^2)\le dN^2$.

## Reproduction

With the base library built, run from the repository root

~~~sh
nice -n 10 lake env python3 -B extensions/boxrise/check.py
~~~

The checker rebuilds the imported extensions, [audits](BoxRiseAudit.lean) all 32 new theorems and replays all 68 declarations of the seven new modules in the Lean kernel. The [earlier checker](../boxes/check.py) covers the imported modules separately.
