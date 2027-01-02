# The first zero lies below 0.46961 in the supersymmetric Kitaev chain

**Brett Kuprel** · Stanford University · Research branch · 31 December 2026

[Combined theorem](extensions/synthesis/B28Verified.lean) · [Strict bounds in Lean](extensions/neighborhood/OpenBracket43.lean) · [Proof at the rational endpoint](extensions/certified/README.md) · [Verification](#verify-the-proofs) · [Research note](output/pdf/B28-strict-bracket.pdf) · [Typst source](paper/B28-strict-bracket.typ) · [Open Quantum Problems B28](https://openquantumproblems.com/p/B28)

Let $E_N(\alpha)$ denote the ground energy of the periodic interacting Kitaev chain of [Miura, Shimomura and Totsuka](https://doi.org/10.1103/PhysRevB.109.085141). Let $e(\alpha)=\lim_{N\to\infty}E_N(\alpha)/N$ and let $p$ be its first zero on $[0,1/2]$. The [strict bracket theorem](extensions/neighborhood/OpenBracket43.lean) gives

$$
0.460135 < p < \frac{100000}{212943}=0.4696092381529329\ldots < 0.46961.
$$

At $u=100000/212943$ the limiting density vanishes. A [perturbation argument](extensions/neighborhood/README.md) proves the same for all couplings in some neighborhood of $u$. Whether the density vanishes on the entire interval $[p,1/2]$ remains open.

| Statement | Lean proof |
| --- | --- |
| A first zero $p$ exists in the periodic model. Below $p$ the density is strictly positive. | [Periodic formulation](extensions/neighborhood/OpenBracket43.lean) |
| At $p$ and $u$, $0<E_N<0.152468363$ for every $N\ge4$. At $u$, $E_N/N<0.000303118018$ whenever $N\ge503$. | [Joint boundary estimate](extensions/interference/CrossWindow.lean) |
| At $\varepsilon=1/u-2=0.12943$, the signed cut ground value is negative and the determinant is nonzero at every length. The largest positive cut root exceeds $0.12943$ at every length. | [Cut theorems](extensions/certified/proof/conclusion/InsetWaveResult.lean) |

The [point verification](extensions/certified/records/full.log) covers 3,303 modules and the separate bracket proof. It checks 87,908 declaration types with [23 axiom lists](extensions/certified/records/axioms.txt). The [strict bracket](extensions/neighborhood/records/certified/replay.log) and [sharper bounds for finite rings](extensions/interference/records/certified/replay.log) have their own checks.

The [submission to OQM](https://github.com/jpbruneton/open_quantum_problems/issues/242) used the [earlier bound](extensions/below/README.md) $p\le50000/106383<0.47$. This branch strengthens that result. The original preprint's uniform gap bound continues to apply on $[500/1031,1/2]$.

## Progress on the single-transition question

This branch extends [v1.8.0](https://github.com/Kuprel/oqm-b28/releases/tag/v1.8.0). The existence of a single transition remains open.

The [12-page note on the two endpoints](output/pdf/B28-walk-counts.pdf) recovers the first zero and the start of the final zero interval using adjacent integer counts. It gives an [exact criterion for one transition](extensions/odds/README.md) in Lean. The [Typst source](paper/B28-walk-counts.typ) is included.

The [15-page paper on marked walks](output/pdf/B28-gap.pdf) proves that a return to positive energy would force a gap in the passing mark fractions at every sufficiently large cut. It gives [three sufficient tests](extensions/fixedfraction/README.md) and their Lean proofs. The [Typst source](paper/B28-gap.typ) is included.

The [12-page paper on the sparse grid](output/pdf/B28-grid.pdf) proves that a return to positive energy would force the normalized counts to grow by a fixed factor over a long run of consecutive indices. It gives both integer tests, the finite energy estimate and the [Lean proof guide](extensions/growth/README.md). The [Typst source](paper/B28-grid.typ) is included.

The [12-page paper on endpoint fractions](output/pdf/B28-endpoints.pdf) proves that a return to positive energy density would force some endpoint fractions to fall by a factor proportional to the ring size. It also proves two ranges of total count inequalities and includes the [Typst source](paper/B28-endpoints.typ).

The [nine-page note on path counts](output/pdf/B28-paths.pdf) gives integer sequences converging to the first zero and to the width of the widest interval of positive density between zeros. It includes the finite walk, the proof of both limits, a table through 18 sites and links to Lean. The [Typst source](paper/B28-paths.typ) is included.

The [15-page research note](output/pdf/B28-spin.pdf) explains how to detect zero density from one spin and how to certify positive density from a finite sum of boundary responses. It includes the sign argument and links each theorem to its Lean proof. The [Typst source](paper/B28-spin.typ) is included.

* [Square rings and missing samples](extensions/synthesis/README.md) give a finite test for a return. If $E_{d^2}(x)\ge3/4$ at even one $x\ge p$ in the window, then $dH_m\ge m$ on every row $m\ge d$. The [combined Lean theorem](extensions/synthesis/B28Verified.lean) states the bounds and the remaining equivalence together.
* [Passing cells form nested covers](extensions/mesh/README.md) at successive refinements by a factor of six. If $H_m$ tests fail before the last pass, [Lean bounds every return](extensions/mesh/MeshReturn.lean) by $968m^2e(\alpha)<(H_m+21)^2$ from the first zero to $1/2$.
* [Every physical ring](extensions/tilt/README.md) satisfies $|E_N(\alpha)-Ne(\alpha)|\le1/4$ for all $N\ge3$ and $0\le\alpha\le1/2$, with a smaller allowance depending on the energies. [Lean proves both directions](extensions/tilt/TiltError.lean) by shifting the coupling of an open chain and averaging over cuts of a ring.
* [Local amplitude ratios](extensions/logratio/README.md). Lean proves that flipping two adjacent bits of a positive cut ground state changes its amplitude by a factor bounded independently of the chain length. The [uniform bound](extensions/logratio/LogRatioGood.lean) applies at every positive parameter up to one, away from zero.
* [How long must the walk be?](extensions/coverage/README.md) proves that any successful joint limit for the first endpoint requires superlinear walk lengths. At all lengths up to an explicit logarithmic factor times the bit count the measured separation is zero and the last low position is missing.
* [Both restoration endpoints from one row of walk counts](extensions/odds/README.md) proves that two indices converge to the two physical endpoints after rescaling. A sublinear separation is necessary and sufficient for one transition. A second test uses integer division for a specified rational coupling.
* [Mark fractions that vary with length](extensions/varying/README.md) proves uniform convergence of the conditional mean excess on compact intervals. A return to positive energy would force a common interval of failures at all sufficiently large cuts. Each cut has one length threshold for the whole interval.
* [A common interval across cut sizes](extensions/fixedfraction/README.md) gives a test at fixed rational fractions. For a constant allowance, a second transition would force the same fractions to fail at every sufficiently large cut and all sufficiently large multiples. Passing examples can use different cut sizes and denominators in each cell.
* [A gap in passing fractions](extensions/bandlocal/README.md) proves that a second transition would force a consecutive block of failing mark counts at each sufficiently large length. On a smaller interval every length must fail. One passing example of any length per cell of arbitrarily fine grids would suffice to rule this out.
* [Signed Gaussian limit](extensions/saddle/README.md) proves strict growth of the expected mark fraction and a centered limit for the difference of the two marked counts at each fixed chain size. Exterior products preserve cancellation when the position of the distinguished step varies.
* [Twelve free bits](extensions/twelve/README.md) pass the strict comparison at independently chosen couplings in the whole interval. Lean combines ten square blocks by symmetry, covering all 16,777,216 entries.
* [A packed matrix transpose and four endpoint tests](extensions/network/README.md) prove strict increase of the one-pin signed value for ten and eleven free bits. The kernel checks over five million entries.
* [Row-packed integer proofs](extensions/lane/README.md) extend the independent coupling comparison to eight and nine free bits, checking every matrix entry by kernel reduction. Lean proves the packing identities and the bounds excluding carries between entries.
* [One matrix for two independent couplings](extensions/conetest/README.md). Kernel-checked integer matrices prove strict increase of the one-pin eigenvalue on $[0.098,0.174]$ for one to seven free bits. The [limit theorem](extensions/conetest/ConeTestGlobal.lean) isolates the remaining unbounded comparison.
* [A positive fraction of failing coefficients](extensions/linearcount/README.md). Under a second transition at least $k/B$ distinct mark counts must violate the comparison at every sufficiently long length, even near a common fraction. The [integer test](extensions/linearcount/LinearCountReturn.lean) allows a sublinear number of exceptions.
* [Cancellation at each mark count](extensions/pairdecay/README.md). For fixed cut and positive weight, [Fourier inversion](extensions/pairdecay/PairDecayIndividual.lean) bounds both $|B_i-A_i|t^i$ and $Z_i t^i$ by $M\lambda_n(t)^{2k}/\sqrt{k}$ uniformly in $i,k\ge1$.
* [Many violations near a single mark fraction](extensions/cluster/README.md). The lower bound on the number of failing coefficients holds in every neighborhood of one fraction strictly between $98/1049$ and $7973/50000$. The [resulting test](extensions/cluster/ClusterReturn.lean) uses just two additional integer inequalities.
* [Counting distinct violations](extensions/crowding/README.md). If the energy returned to positive values, each sufficiently large cut would need at least a constant times $\sqrt{k/\log k}$ different failing coefficients at every sufficiently large walk length $k$, even with the logarithmic allowance in the grid test. [Lean proves the bound and a sufficient integer test](extensions/crowding/CrowdingReturn.lean).
* [A logarithmic allowance and sparse exceptions](extensions/cascade/README.md). A return to positive density would force the excess of forward marks to exceed **any fixed multiple of the binary logarithm of the size** at more than any fixed sublinear power of the rational grid points. Lean proves a [test with exceptions](extensions/cascade/CascadePower.lean) and an [integer coefficient test](extensions/cascade/CascadeInteger.lean).
* [An arbitrarily large allowance per pair of paths](extensions/drift/README.md). A second transition would force the empty start to have more forward marks on average than the singleton start by **more than any fixed constant**, throughout a coupling interval depending on the constant. [Lean proves the exact limiting excess](extensions/drift/DriftMean.lean) and a [sufficient integer test](extensions/drift/DriftInteger.lean).
* [Counting a distinguished forward mark](extensions/accum/README.md). A return to positive density would force a strict deficit of forward marks on paths starting from a singleton, for every sufficiently large cut and then every sufficiently long walk. [Lean proves the limit and the integer test](extensions/accum/AccumReturn.lean). All [249,073 finite comparisons](extensions/accum/records/counts.log) through 22 bits passed.
* [An insertion position proportional to the cut size](extensions/linear/README.md). If the density turns positive again, some loss must occur at a position $k$ with $k+1>\delta n$ for a fixed $\delta>0$ at every sufficiently large cut. [Lean proves](extensions/linear/LinearReturn.lean) this by propagating the sum of all single flips. The coefficient is very small.
* [A lower bound on the insertion position](extensions/latepos/README.md). A return to positive density would force a loss at some position $k\ge\lfloor\sqrt{n/8}\rfloor$ at each sufficiently large cut. [Lean proves](extensions/latepos/ReachReturn.lean) this using a uniform bound on the contribution of each set bit.
* [One forward move at a fixed position](extensions/arrow/README.md). At every sufficiently large cut, a return to positive density would [force this move to reduce the singleton fraction](extensions/arrow/ArrowReturn.lean) for every sufficiently long even suffix. The first position always passes. All 530,492 coefficient comparisons in the [finite checks](extensions/arrow/records/counts.log) passed at 2 through 18 bits.
* [Where an adjacent increase would have to occur](extensions/zoom/README.md). A return to positive density forces increases in every neighborhood of a single mark fraction between $98/1049$ and $7973/50000$. [The Lean test](extensions/zoom/ZoomBracket.lean) only needs comparisons inside that range, of width less than 0.067.
* [One fixed interval of failing fractions](extensions/modal/README.md). A return to positive energy forces a uniform relative increase at every index in one fixed interval of mark fractions on all sufficiently large rings. The [integer criterion](extensions/modal/ModalTest.lean) allows each rational fraction to use its own sequence of sizes.
* [Consecutive increases](extensions/runs/README.md). If positive energy returns at $\beta$, then for every ring with $Ne(\beta)\ge25$ the normalized path counts must increase on a block of more than $(1-2\beta)\min(1,e(\beta))N^2/3$ consecutive indices. [Lean proof](extensions/runs/MarkRunMany.lean).
* [How many rows must fail?](extensions/boxrise/README.md) If the density returns to a positive value $e$ after a zero above $23/50$, then for every $N$ with $Ne\ge26$, more than $eN^2/\log(4N^2)$ distinct rows must violate an adjacent comparison. [Lean proof](extensions/boxrise/BoxRiseSparse.lean).
* [Two equal path counts](extensions/boxes/README.md). A single coefficient of paths of length $2N^2$ gives an exact zero-density criterion. Adjacent comparisons in a small square would prove a single transition if verified for arbitrarily large rings. [Lean proves the implication](extensions/boxes/BoxesWindow.lean).
* [A marked-step comparison](extensions/shade/README.md). Lean proves $R_j\le P_j$ and $2(j+1)P_{j+1}\le 3(L-j)P_j$ at all lengths. [A return would require an adjacent increase](extensions/shade/ShadeSearch.lean) at $5i+7<3L$.
* [A forced flip halfway through a path](extensions/hinge/README.md). A return to positive density forces two opposite strict inequalities among integer counts at every sufficiently large cut and then every sufficiently long even half-length. [Lean proves the obstruction](extensions/hinge/HingeReturn.lean).
* [Two directions of a marked move](extensions/duo/README.md). Lean proves a two-variable count identity and an explicit bound on every coefficient. If the density returns to a positive value, the [covariance of the two counts](extensions/duo/DuoEnergy.lean) divided by the product of their weights must grow at least linearly with the path length at some positive weights.
* [A bound from singleton paths](extensions/firsthit/README.md). At $k=N^2$ steps with at least $k/20$ marks in each direction, the count is at most $361/(N+360)$ of the product of the two binomial rows. Lean also compares one forward mark with two for every reverse count through length $N+2$.
* [A lower bound for walks shorter than the ring](extensions/untouched/README.md). Lean proves the multinomial lower bound and adjacent comparisons for a growing range of positive counts. The proof uses products of spin signs on sets of sites.
* [An escape estimate for unmarked walks of every length](extensions/escape/README.md). The rightmost occupied site gives an exponential return bound with a finite-ring error. For $N\ge259$ and $k\le N^2$ the squared norm of the vector of expected visits is at most $4001N^3$.
* [Bounding the contribution from marks](extensions/insertions/README.md). Lean bounds the first moment of the ordinary singleton return counts and the total change from adding either kind of mark at weight $s$ with $12ks\le1$. Both estimates cover $k=N^2$.
* [Unequal weights and a uniform error bound](extensions/tiltedreturns/README.md). A discounted sum between the first and last marks controls the difference from the ordinary mass at $k=N^2$, including weights that grow with the target counts.
* [Strict adjacent comparisons at quadratic time](extensions/quadraticcounts/README.md). At $k=N^2$, Lean proves strict decrease in either count for every fixed pair of positive counts on all sufficiently large rings. The explicit square of counts grows on the order of $N^{1/4}$. The result leaves the regime of positive fractions of $k$ open.
* [Strict comparison of the walk weights at short times](extensions/lightwalk/README.md). For $0\le t<s$ the normalized walk sum is strictly smaller at $s$ when $1\le k<N$ and $16\lceil k/2\rceil<Ns^2$. A separate exponential upper bound holds at every later time, including $N^2$ for large rings.
* [A return law that reverses its relative rate](extensions/rebound/README.md). At every zero of the density in the open interval, the ratio of drop probabilities raised to the reciprocal length must increase somewhere on every sufficiently large ring. The law is within $1/(1+Ns^2)$ of a geometric distribution in total variation.
* [One first-return probability](extensions/trail/README.md) at length $2\lfloor N^2/2\rfloor+2$ tests any coupling in $[0.46,0.47]$. For every $N\ge417$ a probability below $2^{-9N}$ proves positive density. A pass gives $E_N<3.12$ and $Ne<3.37$. [Lean proves](extensions/trail/TrailTest.lean) a comparison between two couplings at this same length that would suffice for a single transition.
* [First returns to a single occupied site](extensions/hit/README.md). The best exponential rate for this probability law differs from $1-2e(\alpha)$ by at most $2\alpha/\sqrt N+7/(2N)$. [Lean proves](extensions/hit/HitTest.lean) that a return to positive density is equivalent to exponential separation of probabilities at equal lengths.
* [Counting resets](extensions/pascal/README.md). A return to positive density forces an exponential increase in the normalized counts among indices $0\le j\le 2k/23$ for every sufficiently large $N$, with $k=N^2$. [Lean proves the implication](extensions/pascal/PascalTest.lean). The [finite checks](extensions/pascal/records/ratios.log) give strict log-concavity throughout both normalized rows at $3\le N\le22$.
* [Pinned endpoint counts](extensions/pinrow/README.md). If the energy density turns positive again, [Lean proves](extensions/pinrow/PinRowEscape.lean) that an integer count ratio must fall by a factor at least of order $\sqrt{n+1}$ on long walks. [The finite tests](extensions/pinrow/records/counts.log) find increases at every adjacent pair for 2 through 12 bits and lengths through 108.
* [Inserting a bit anywhere](extensions/slide/README.md). [Lean proves](extensions/slide/SlideRatio.lean) an exact ratio of $\sqrt2-1$ at the center of every even cut. A second transition would [force another ratio](extensions/slide/SlideTest.lean) to approach an explicit target at arbitrarily large even cuts.
* [Four boundary overlaps](extensions/walsh/README.md). A [Walsh transform](extensions/walsh/WalshTransform.lean) bounds each mixed signed flip by the same positive reference overlap at every site. A return to positive density would [force](extensions/walsh/WalshRare.lean) an explicit two by two matrix to become almost diagonal outside a set of sizes of finite harmonic sum.
* [Orthogonal pairs at cut roots](extensions/prefix/README.md). [Lean bounds](extensions/prefix/PrefixProjection.lean) cancellation in the signed derivative using partial charges. A scalar inequality at the interior roots of arbitrarily large sizes would prove the single transition.
* [A test with two vectors](extensions/reset/README.md). A [finite identity](extensions/reset/ResetSecant.lean) gives the density after a first zero as a limit of normalized overlaps. [Lean proves](extensions/reset/ResetFinite.lean) that inequalities on pairs of integer coefficients would suffice for a single transition at arbitrarily large sizes and walk lengths.
* [Comparing one-pin increments](extensions/stepgain/README.md). Two [overlap identities](extensions/stepgain/StepGainStep.lean) give a [uniform bound at moving determinant roots](extensions/stepgain/StepGainBudget.lean). A sufficient comparison for a single transition allows a loss growing as the square root of the length, and only needs to hold on a set with divergent harmonic sum.
* [A test on squared differences](extensions/occup/README.md). The [exact slope identity](extensions/occup/OccupMargin.lean) separates the positive vacuum term from pairs of adjacent occupation counts. A second transition would force a [specific inequality](extensions/occup/OccupTest.lean) to fail on a slice after an odd-numbered occupied bit at every sufficiently large cut.
* [Where a negative contribution must occur](extensions/farsign/README.md). For a second transition, an individual signed flip must give a large negative contribution at least logarithmically far from the left boundary. The [test on individual sites](extensions/farsign/FarSignTest.lean) and an [exponential separation bound](extensions/farsign/FarSignGap.lean) are proved in Lean.
* [An increasing sequence of interior roots](extensions/turn/README.md). Although both extreme roots decrease with size, [Lean proves](extensions/turn/TurnEnd.lean) that another transition is equivalent to an increasing sequence of roots of a specified kind. It also [forces](extensions/turn/TurnTest.lean) a nonpositive direction and three small positive overlaps outside a set of finite harmonic sum.
* [Position of a directed step](extensions/voter/README.md). A [Lean theorem](extensions/voter/VoterReturn.lean) shows that positive energy above the first zero would force a positive fraction of positions to beat the first position by a fixed margin on each of a positive fraction of successive mark counts. A separate [integer experiment](extensions/voter/records/positions.log) finds strict decreases at all 240,799 nonconstant comparisons on 4 through 16 sites at length $N^2$.
* [Consecutive ratios](extensions/growth/README.md) give a second test on the sparse grid. [Lean proves](extensions/growth/GrowthReturn.lean) that a return to positive density would force a fixed factor of growth of the normalized counts for at least $N^2/(12d)$ consecutive steps on every row $m\ge8d$, for some fixed integer $d\ge4$. This includes every index between the samples.
* [A sparse grid of $m+1$ counts](extensions/probe/README.md) tests every coupling in $[11/24,1/2]$ on $36m^2$ sites. A pass bounds the density by $1/(2m^2)$ throughout a cell. A failure proves positivity there. [Lean proves](extensions/probe/ProbeOmitted.lean) that the number of failures before the last pass, divided by $24m$, converges to the total length of all returns to positive density above the first zero.
* [Two integer sequences](extensions/frontier/README.md) locate the first zero $p$ and the supremum $q$ of the couplings of positive density in $[0,1/2]$. For the one-coefficient test, let $W_N$ count the indices from the first failure through the last pass, or zero if every failure comes later. [Lean proves](extensions/frontier/FrontierOverlap.lean) that $W_N/(4N^2+2)$ converges to $q-p$. A single transition is equivalent to $W_N=o(N^2)$.
* [One integer comparison per size](extensions/central/README.md) detects zero density for $11/24\le\alpha\le1/2$. Use the prescribed mark count $\lfloor(2N^2+1)(1-2\alpha)\rfloor$. [Lean proves](extensions/central/CentralTest.lean) that one failure certifies positive density, while a pass gives $Ne(\alpha)<13$. Zero density is equivalent to passing at arbitrarily large sizes.
* [One endpoint fraction](extensions/fraction/README.md) recovers the energy density with an error bound uniform in the coupling. To prove a single transition it suffices that at length $N^2$ the fractions of paths with one occupied site at each end decrease by at most a factor of $o(N)$ between any two increasing mark counts, along some unbounded sequence of sizes. [Lean proves](extensions/fraction/FractionSquare.lean) that a second transition would force decreases by a factor at least proportional to $N$. A [midpoint check](extensions/fraction/midpoint.py) independently reproduces [1,255 pairs of counts](extensions/fraction/records/midpoint.log) through 15 sites by propagating both endpoint conditions.
* The [singleton return bound](extensions/walkgap/README.md) transfers the half-coupling gap to the odd walk and controls a weighted sum of return counts through $100N^2$ steps, for $N>512$.
* At length $k=N^2$ the strict comparisons hold through [index $1+\lfloor N/1000\rfloor$](extensions/initialrange/README.md). The [first six comparisons](extensions/forward/README.md) and the [last twelfth](extensions/terminal/README.md) still hold at every length. The [remaining hypothesis](extensions/initialrange/InitialRangeMiddle.lean) only concerns $j\ge6$ with $N<1000(j-1)$ and $12j<11k$ for arbitrarily large rings.
* [The fraction of paths with a single occupied site at both endpoints](extensions/endpoint/README.md) gives an exact zero-density test. For a single transition it would suffice that this fraction increases with the number of marks at one even length $L\ge N^2$ for arbitrarily large sizes. [All the comparisons are strict](extensions/endpoint/records/fractions.log) at $L=N^2+(N\bmod 2)$ and $L+1$ through 22 sites.
* [Paths with one occupied site at each end](extensions/returns/README.md) give an exact recurrence for the free path counts. [Lean proves](extensions/returns/ReturnStrict.lean) the first four adjacent comparisons at every ring size and every length, including strict inequalities at indices 1, 2 and 3 when those indices occur.
* The [last selected index and largest gap](extensions/pathgap/README.md) in a table of path counts give two limits. They recover $p$ and the width of the widest possible return to positive density between zeros. The latter limit exists unconditionally. Lean proves that a single transition is equivalent to a largest gap of $o(N^2)$. The [largest gap](extensions/pathgap/records/selected.log) equals one through 22 sites.
* A [path count on the ring](extensions/survival/README.md) detects zero density using one polynomial inequality per size. A single change of coefficient sign at arbitrarily large sizes would [prove a single transition](extensions/survival/SurvivalCrossing.lean). [Integer checks](extensions/survival/records/counts.log) verify the sign pattern through 22 sites.
* The [neighborhood theorem](extensions/neighborhood/README.md) makes both upper estimates strict. It applies at [the sharper point](extensions/neighborhood/InsetOpen43.lean) and at [the point submitted to OQM](extensions/neighborhood/InsetOpen635.lean).
* The [one-pin criterion](extensions/splice/README.md) detects positive density from a single cut whose least squared charge reaches $1/2$. The [comparison theorem](extensions/splice/SpliceInterval.lean) reduces the interval question to a bound on ratios of ground-state amplitudes at two couplings. The comparison must hold uniformly in the length.
* A [finite-ring test](extensions/surface/README.md) and [two trial states](extensions/closure/README.md) bound the total periodic energy at every zero. The [joint trial](extensions/interference/README.md) improves the bound for all $N\ge4$ in the transition window.
* [Lean checks the periodic comparison from three through twelve sites](extensions/greendozen/README.md) over the full open interval of real couplings. The [combined theorem](extensions/greendozen/GreenPackDozen.lean) includes the integer arithmetic for [3–10](extensions/greentable/README.md), [11](extensions/greenpack/README.md) and 12 sites.
* The [integer rows for the inverse energy test](extensions/greenrows/README.md) give the physical ring comparison in Lean for any partition with consistent rows.
* A [full-basis integer calculation](extensions/greenfull/README.md) checks every ordered pair of odd configurations through eleven sites without summing over rotation classes.
* A [three-vector test](extensions/cutbarrier/README.md) uses six signed matrix-vector products to enclose every positive cut root and prove uniqueness. Lean verifies the [test and derivative conclusion](extensions/cutbarrier/CutBarrierScale.lean) for any size. [Two vectors alone](extensions/cutbarrier/CutBarrierWindow.lean) would suffice if the resulting interval widths tend to zero along unbounded sizes.
* The [three-vector certificates](extensions/cutdata/README.md) pass an independent integer check for every cut from 2 to 20 free bits. The root enclosure has radius below $3.67\times 10^{-26}$ at 20 free bits.
* Lean proves a [packed implementation of the signed cut](extensions/cutbits/README.md) and checks when a single integer comparison and mask establish componentwise nonnegativity.
* A [Lean checker](extensions/cuttest/README.md) converts a Boolean equality on four packed numbers and the scalar inputs to uniqueness, an explicit root interval and a positive derivative pairing.
* The [block checker](extensions/cutblocks/README.md) proves the same conclusions while checking a block of coordinates at a time. It includes terms that flip bits across block boundaries.
* [Lean proves uniqueness and a positive derivative pairing through sixteen free bits](extensions/cutseq/README.md). For each cut with 2–16 free bits the [kernel checks](extensions/cutseq/records/replay.log) also establish a narrow rational interval containing its root.
* [Lean proves uniqueness and positive derivative pairings for every cut through 18 free bits](extensions/cutfast/README.md), with explicit enclosures for [17](extensions/cutfast/CutFastN17.lean) and [18](extensions/cutfast/CutFastN18.lean) bits.
* Lean proves [uniqueness and a positive derivative pairing through 20 free bits](extensions/cutgrid/README.md). The [combined theorem](extensions/cutgrid/CutGridResult.lean) covers every size from 0 to 20. At the largest size the [proof](extensions/cutgrid/CutGridN20.lean) checks all 1,048,576 coordinates.
* [Neighboring flips](extensions/cutlocal/README.md) give a [necessary condition for a second transition](extensions/cutlocal/LocalFlipTransition.lean). A signed sum of products of two neighboring differences must be negative at every sufficiently large cut. [Integer checks](extensions/cutlocal/verified.log) find positive sums throughout the finite cases with 2–20 free bits.
* The [combined Lean proof through 21 free bits](extensions/cutnext/CutNextResult.lean) includes [all 2,097,152 coordinates](extensions/cutnext/CutNextN21.lean) at the largest size. The [checker](extensions/cutnext/README.md) regenerates its data and separately tests both local signs on 1,048,576 suffixes.
* The [22-bit extension](extensions/cutplus/CutPlusResult.lean) proves uniqueness and a positive derivative through 23 cut sites. It [checks 4,194,304 coordinates](extensions/cutplus/README.md) in Lean and both local signs on 2,097,152 suffixes externally.
* The [23-bit extension](extensions/cutstep/CutStepResult.lean) proves uniqueness and a positive derivative through 24 cut sites. Lean checks [8,388,608 coordinates](extensions/cutstep/README.md), with separate integer checks of both local signs on 4,194,304 suffixes.
* The [24-bit extension](extensions/cutmore/CutMoreResult.lean) proves uniqueness and a positive derivative through 25 cut sites. It uses a [matrix-free generator](extensions/cutmore/speed.py) and [1,024 verified blocks](extensions/cutmore/README.md) for 16,777,216 coordinates.
* The [25-bit extension](extensions/cutreach/CutReachResult.lean) adds the 26-site cut. Lean verifies its unique positive root and positive derivative using [2,048 blocks](extensions/cutreach/README.md) for 33,554,432 coordinates.
* [A negative component at 22 free bits](extensions/cutraise/CutRaiseExample.lean) rules out an entrywise positivity shortcut for the alternating creation sum with parity. [Lean proves](extensions/cutraise/README.md) that the interval argument can tolerate some negative entries and gives the growth rate that would suffice.
* [Changing one field](extensions/onefield/README.md) would have to produce a second zero at every sufficiently large cut if there were a return to positive density. [Lean proves](extensions/onefield/OneFieldTest.lean) that it suffices to rule this out for the interior sites along any unbounded sequence of sizes.
* [Changing only the transition into an occupied site](extensions/tiltfield/README.md) makes the squared charge linear in the change. [Lean proves](extensions/tiltfield/TiltFieldTest.lean) that a second bulk transition would force a negative real eigenvalue with a strictly positive right eigenvector at every sufficiently large cut.
* [The same test in half the dimension](extensions/halfsite/README.md) keeps just the configurations with one bit empty. [Lean proves exact reconstruction](extensions/halfsite/HalfSitePair.lean) and gives [linear inequalities](extensions/halfsite/HalfSiteLinear.lean) sufficient for a single transition.
* [One-site certificates](extensions/siteproof/README.md) prove a positive local slope and exclude a second directed zero. [Lean verifies the endpoint criterion](extensions/siteproof/SiteProofRoot.lean). [Independent integer checks](extensions/siteproof/records/integers.log) pass all 153 interior-site cases through 18 free bits.
* [Strict local slopes through 16 free bits](extensions/sitebits/SiteBitsLarge.lean) are now checked directly in Lean. All [120 interior-site cases](extensions/sitebits/README.md) also rule out a second directed determinant root for every positive field change.
* [Strict local slopes through 18 free bits](extensions/sitemore/SiteBitsN18.lean) extend both conclusions to [153 interior-site cases](extensions/sitemore/README.md).
* [An exact signed-energy identity](extensions/kink/KinkBudget.lean) separates adjacent and more distant contributions to the slope. [Two sufficient inequalities](extensions/kink/README.md) reduce the all-size question to bounds on these contributions.
* [An explicit reflection](extensions/reflectcut/README.md) fixes the positive cut ground vector and proves [strict inequalities](extensions/reflectcut/ReflectCutPrefix.lean) for the amplitudes after any initial string of empty sites.
* [Equal slopes at reflected sites](extensions/mirrorsite/MirrorSitePair.lean) reduce the [local transition test](extensions/mirrorsite/README.md) to the first half of each cut.
* [Reflection of partial charges](extensions/frontmirror/README.md) gives a sum formula at all lengths. A [second transition](extensions/frontmirror/FrontMirrorTest.lean) would require the negative interior contribution to cancel both positive endpoints on every sufficiently long cut.
* [Fixing a tail can reverse the sign](extensions/tailnegative/README.md). At the 23-site root Lean proves a positive average over the first four terms and a conditional average below $-1/1000$ on the same vector.
* [Occupied branches](extensions/markedoverlap/README.md). Lean centers the derivative formula at any site and proves that two distinct positive roots force a negative sum of mixed overlaps.
* [Weakening a bond](extensions/weakbond/README.md). Lean proves that a second transition forces two zeros on a single bond at every sufficiently large cut. The weaker strength must be at least $\sqrt{2}\,t$.
* [Both shorter chains](extensions/weakarm/README.md). Lean proves a strict lower bound from the two separated ground energies and a constraint on both spectral gaps that eliminates the unknown bond strength.
* [Gaps of the separated chains](extensions/junctiongap/README.md). Lean bounds the product of the lowest energy and the first excitation energy of the separated system by the square of the weaker bond strength.
* [A partial Walsh basis](extensions/partialbasis/README.md). Lean shows that a return to positive density would force failure of every rotation of a junction bit at some bond on each sufficiently long cut.
* [Conditional signs through 26 sites](extensions/momentcheck/README.md). External interval checks certify an explicit rotation on all 324 bonds across the cuts and count exactly 399,192 negative partial charge averages at 26 sites.
* [A vacuum rotation at each bond](extensions/anchorangle/README.md). Lean reduces the sign test to one quadratic inequality for each pair of arm labels, using reflection to supply the other component.
* [Powers from the empty configuration](extensions/anchorpower/README.md). At each sufficiently long cut, reentry would require a fixed label with a strictly negative quadratic expression for every sufficiently high matrix power. Lean proves convergence and this conditional statement.
* [Two integer matrices and a signed bond](extensions/powerwords/README.md). Reentry would force negative products at a common bond for two different choices of integer matrices, for all sufficiently large pairs of product lengths.
* [Bounds on signed products](extensions/wordlength/README.md). For a pair of words starting at the empty and constant vectors, the sign is nonnegative whenever $4a+2b\le n$ for the two letter counts combined. The bound is uniform in the number of free bits.
* [Using both word lengths](extensions/wordfraction/README.md). The signed product is nonnegative for $j+k\le(\log 2)n/2$. At 503 sites the exact inequality covers totals through 174 and the pair of lengths 1 and 609. The lengths count matrix factors.
* [Packed quadratic forms](extensions/packform/README.md). A deterministic integer evaluation certifies equality of bounded matrix products and verifies the positive forms used in window estimates.
* [Signed energy through separation two](extensions/kinknext/README.md). For every cut from five free bits and $0.098\le t\le0.18$, the contribution through separation two is strictly positive at a positive kernel vector. Reentry would require a negative sum from larger separations.
* [A large one-pin eigenvalue with a steep negative slope](extensions/armdrop/README.md). A second transition would force $s>c\sqrt{n+1}$ and $u^\top\Gamma_n u<-Ks$ at the same parameter for every sufficiently large size, for any fixed $K\ge1$ and some $c>0$.
* [A fixed eigenvalue test](extensions/armbarrier/README.md). It suffices to prove a positive slope at $s=1$, or a uniform lower bound on the slope for $1<s<1.001$, at arbitrarily large sizes.
* [Two parity sections](extensions/armpair/README.md). A second transition would force an arbitrarily negative mixed slope relative to the charge, even for positive vectors on which the squared charge exceeds any prescribed fixed multiple of the vector in every coordinate.
* [Comparing two couplings](extensions/armmap/README.md). The single-transition question is equivalent to a countable family of finite tests with rational matrices and two endpoint inequalities per interval. A second version allows sparse lengths and different sizes on each side.
* [Logarithmic slope test](extensions/armlog/README.md). One may restrict the one-pin test to any fixed polynomial range of heights and allow a logarithmic loss. A second transition would force a quantitative violation against every shorter chain.
* [Local flip balance](extensions/bondbalance/README.md). Two singular bond strengths force an exact equality between opposite flips. Resolving the two-arm estimate along a second direction gives a tighter constraint and a linear test using only the original root.
* [A two-site condition in the infinite chain](extensions/bulkstate/README.md). Lean constructs a translation-invariant minimizing state. Any return to positive density would force its field below $-K e\log(1/e)$ on an open interval at arbitrarily low positive density, for every fixed $K\ge 0$.
* [Finite-ring bounds at positive density](extensions/bulkedge/README.md). At every $0.46\le\alpha\le 0.47$ and $N\ge4$, Lean proves $E_N< (N-2)e + 0.15299639 + 1.11\sqrt{e}$. The proof controls the two ends of a long block with a constant independent of its length.
* [Height and area of any return](extensions/crown/README.md). After any zero up to $1/2$, $e\le1.3129711\times10^{-6}$ and its integral is at most $1.0608041438\times10^{-9}$. These are unconditional bounds on the limiting density.
* [Every ring from the first zero onward](extensions/afterzero/README.md). For $N\ge503$, $E_N/N<0.00030317627034$ on $[p,100000/212943]$, $E_N/N<0.00030422592225$ on $[p,0.47]$ and $E_N/N<0.00038531567197$ on $[p,1/2]$. These bounds allow several transitions.
* [A quantitative cut estimate through 2,299 sites](extensions/windowsites/README.md). For $0.126\le\varepsilon\le0.12943$, the squared cut charge is at least $0.07632377 I$ on 7 through 503 sites and at least $1.27248\times10^{-8} I$ on 7 through 2,299 sites.
* [First roots through 2,449 sites](extensions/span/README.md). Lean puts the first positive determinant root above $0.127666$ for every $N\le2449$. The proof covers $0.13$ through 2,019 sites.
* [Squared mass obstruction](extensions/kinksquare/README.md). A nonpositive slope at a positive root requires $K\le d/(1+d)$ for $d=(n+1)t^2$. A sharper test controls the longer contributions by their squared norm.
* [Neighboring-cut identity](extensions/turnflow/README.md). Lean ties the spacing of two roots to a single branch of the larger cut and gives a linear test allowing size-dependent bounds on a divergent reciprocal series.
* [A half-dimensional test](extensions/halfcharge/README.md). Lean turns a directed second zero into an eigenvalue on half the coordinates, proves a strict interval for its size and gives two quadratic tests at the original root.
* [Minimum local slope](extensions/lowmirror/README.md). Lean restricts the half-dimensional test to a minimizer in the left half, bounds the size of a second field change from both sides and gives linear and quadratic criteria.
* [Bounding the adjacent weight](extensions/kinkwindow/README.md) reduces the estimate $3A<K$ at all lengths to four free bits in Lean. [Exact integer checks](extensions/kinkwindow/verify.py) establish the local inequalities for $0.098\le t\le0.18$ outside Lean.
* [The quadratic certificate library](extensions/kinkmatrix/README.md) proves strict positivity by integer square remainders and handles cubic interpolation between consecutive parameter values in Lean.
* [The full four-bit proof in Lean](extensions/kinklocal/README.md) discharges all 24 positivity checks and proves $3A<K$ for every cut root with $n\ge3$ and $0.098\le t\le0.18$.
* [The long range test](extensions/kinkrange/README.md) proves in Lean that a second transition would require $0<K-3A\le -B$ at an interior root at every sufficiently large length.
* [A weighted sum over bonds](extensions/bondmoment/README.md) determines the total slope at a cut root. A second transition would force this sum to be negative on every sufficiently large cut.
* [Packed signed dot products](extensions/cutdot/README.md) give an exact Lean computation of local cut overlaps by multiplying large integers.
* [Local slopes rise toward the center](extensions/risebits/README.md) on all cuts from 4 through 17 sites. The weighted sum over bonds is strictly positive there.
* [Local slopes through 21 sites](extensions/risemore/README.md) extend the strict ordering to four larger cuts. The smallest increase in their integer samples is 8,171, with five sufficient for the comparison.
* [Local slopes at 22 and 23 sites](extensions/risehigh/README.md) extend the strict ordering by two lengths. The Lean proofs compare integer samples on regenerated root certificates.
* [Local slopes at 24 sites](extensions/riseplus/README.md) verify strict ordering by grouping the signed products. The smallest increase in the integer samples is 15,091, with five sufficient.
* [Local slopes at 25 sites](extensions/risestep/README.md) verify strict ordering by grouping the signed products. The smallest increase in the integer samples is 7,362, with five sufficient.
* [Local slopes at 26 sites](extensions/risereach/README.md) verify strict ordering by grouping the signed products. The smallest increase in the integer samples is 14,455, with five sufficient.
* [Independent integer checker](extensions/cutcheck/README.md). A direct expansion of the squared charge reproduces all archived certificate and sign results for 2 through 25 free bits. The tests compare 2,094 inputs against the Python reference.
* [Lean verifies unique positive roots](extensions/cuteleven/README.md) at every cut from zero to eleven free bits. The [new kernel replay](extensions/cuteleven/records/replay.log) covers the eleven-bit case, with the [earlier cases](extensions/packedcut/README.md) checked separately.
* [One polynomial column](extensions/sourcepoly/README.md) detects every positive root of a cut charge using matrix-vector products. The [integer calculations](extensions/sourcepoly/verification.log) pass through 14 free bits with a full coordinate sum. Using the vacuum coordinate alone gives 659 negative coefficients at 14 free bits.
* A [coefficient test in two degree orders](extensions/axes/README.md) gives strict increase of a polynomial ratio even with independent positive site weights. Lean proves that certificates at unbounded sizes imply a single transition. [Exact calculations](extensions/siteweights/README.md) verify all the field comparisons through seven sites.
* The [positive-root test](extensions/localize/README.md) gives a sufficient condition for the signed cut determinant to have exactly one positive root. Lean verifies the criterion. [Integer calculations](extensions/localize/roots.log) check it through 30 free bits (31 sites), extending the [exact determinant calculation](extensions/krylov/README.md) through 16 bits.
* If a second transition exists, [a whole interval of couplings](extensions/descent/README.md) must have negative energy response on every sufficiently long cut, even for nearly minimizing trial vectors. [The resulting test](extensions/descent/FallTest.lean) only asks for trials at rational couplings and allows a different sequence of lengths for each coupling and tolerance. [A sharper test](extensions/relative/README.md) allows the response to be negative by any fixed multiple of the trial energy. A [sufficient matrix inequality](extensions/relative/RelativeCone.lean) reduces the check at one length to a linear feasibility problem.
* [The first bond](extensions/boundary/README.md) detects zero bulk energy through a local expectation in the one-pin ground state. The [finite error estimate](extensions/boundary/BoundaryGrid.lean) is independent of the starting length. A single transition is [equivalent to a comparison](extensions/boundary/BoundaryLocal.lean) of that bond at two arbitrarily close rational couplings. The comparison at unbounded lengths remains open.
* [One first-bond measurement per length](extensions/propagate/README.md) suffices even on the ordinary chain, with all coefficients equal. At positive density the [normalized shortfall](extensions/propagate/PropagationGap.lean) has a strictly positive lower bound for all sufficiently large lengths and every allowed first coefficient. A [weaker comparison](extensions/propagate/PropagationSparse.lean) would prove a single transition even if it holds at only a small positive fraction of lengths in selected blocks.
* The [single-spin test](extensions/harnack/README.md) uses the overlap with a single flipped bit at any fixed distance from the left end. Its squares are summable at zero density and have harmonic order at positive density. A [uniform Harnack inequality](extensions/harnack/HarnackPair.lean) controls the effect of moving the measurement.
* The [sixth-power criterion](extensions/sixth/README.md) improves the exponent from 26 to 6 for $t=1/\alpha-2\ge1/8$. A finite partial sum reaching the threshold proves positive density.
* A [summability test](extensions/amplified/README.md) strengthens the derivative criterion. For $t=1/\alpha-2\ge1/8$ the density vanishes exactly when the 26th powers of the derivative errors are summable. The [comparison that would prove a single transition](extensions/amplified/AmplifiedTransition.lean) allows a factor linear in the length after taking powers.
* A [quotient of integer polynomials](extensions/excursions/README.md) converges to the boundary derivative. The [comparison theorem](extensions/excursions/ExcursionComparison.lean) reduces a sufficient condition for a single transition to signs of two by two minors. The [finite checks](extensions/excursions/records/coefficients.log) cover 1,066 pairs of sizes and iteration counts. The unbounded comparison remains open.
* A [single linear solve](extensions/susceptibility/README.md) gives the [right derivative](extensions/susceptibility/SusceptibilityExpansion.lean) of the first bond when the first coefficient is zero. At zero density this derivative tends to one with length. At positive density it stays strictly below one by a uniform margin at all sufficiently large lengths. A [comparison of these derivatives](extensions/susceptibility/SusceptibilityComparison.lean) would settle the transition question.
* A [weighted coefficient test](extensions/coneweights/README.md) uses two bit flips, a polynomial recurrence and row inequalities to compare the energies at all real couplings on one ring. The [integer checks](extensions/coneweights/verification.log) pass through 14 sites on rotation classes and through 11 on the full odd sector.
* [Retaining squares](extensions/conesquare/README.md) strengthens the row comparison. Lean proves [why it works](extensions/conesquare/ConeSquareBound.lean), [how to rule out every scaling for a given coefficient](extensions/conesquare/ConeSquareReject.lean), and [a strict separation of the tests](extensions/conesquare/ConeSquareExample.lean). The [15-site calculation](extensions/conesquare/large.log) finds a degree-one obstruction to every positive row scaling and passes with one retained square.
* **Limit of both inverse-charge row tests.** [Lean proves](extensions/conelimit/ConeLimitBound.lean) that neither test can pass on any ring with at least $10^{65}$ sites. One [product vector at $5/11$](extensions/conelimit/README.md) violates the sign needed on the whole cone. The physical energy comparison only needs a ground vector and remains open at unbounded sizes.
* **Limit of entrywise Green comparisons.** [Lean proves](extensions/greenlimit/GreenLimitFinal.lean) that at $9/20$ and $5/11$ every allowed common source fails on every ring with at least $10^{130}$ sites, even with a factor of $1.0055$. The [proof](extensions/greenlimit/README.md) uses the same product vector and a restriction on which occupation numbers the source can mix.
* **Grouping cannot restore the comparison.** [Lean rules out](extensions/rowslimit/RowsLimitFinal.lean) unbounded certificates for the compressed coefficient test, including arbitrary partitions with consistent rows. [Two entries of the reduced inverses](extensions/rowslimit/README.md) violate the required comparison, even for asymmetric reductions.
* **Scalar test for the full zero set.** [Lean proves](extensions/greenpower/GreenPowerThreshold.lean) that zero density is equivalent to passing one inverse-moment threshold on unbounded ring sizes. A [single sign change](extensions/greenpower/README.md) would suffice for the interval proof. The external integer checks cover 3 through 12 sites.
* [Pairing two columns](extensions/greenhalf/README.md) reduces the number of inverse steps to half the exponent, rounded up. The [external calculation](extensions/greenhalf/verification.log) extends the scalar sign test to 13 sites using seven solves.
* [Streaming the coefficients](extensions/greenstream/README.md) reduces memory and gives a [zero-density criterion](extensions/greenstream/GreenStreamRate.lean) using $2^d$ inverse steps on $d2^d$ sites. Both [full](extensions/greenstream/full.log) and [shorter](extensions/greenstream/short.log) calculations pass through 15 sites. A [sparse recurrence](extensions/greenstream/proposal.hpp) generates the common input polynomial.
* The [inverse charge test](extensions/inversecone/README.md) shows that any return would violate every fixed lower bound on a whole interval. One ground vector per ring witnesses all those violations. A sum over a short block of rational parameters also suffices to test for one transition.
* [An inverse matrix comparison](extensions/green/README.md) bounds the scaled periodic energies at two couplings. The Lean implication works at all sizes under its matrix hypotheses. The [exact polynomial tests](extensions/green/verification.log) cover 3 through 16 sites and the full open parameter range.
* On 3 through 33 sites, a [secant test](extensions/slope/README.md) gives strict increase of $2E_N/\alpha^2$ in $t=1/\alpha-2$ for $0.129\le t\le0.174$. Lean verifies the implication from the integer inequalities. The numerical check covers 352 intervals.
* The [polynomial criterion](extensions/momentsum/README.md) is equivalent to a single transition. For each length it asks for two integer polynomials with opposite signs on adjoining intervals. [Exact calculations](extensions/momentsum/records/coefficients.log) give the required pairs for the first nine lengths. The proof for unbounded lengths remains open.
* The [power iteration test](extensions/walk/README.md) gives a sufficient sign condition for a single transition using polynomials of degree at most $2n^2$ for $n$ free bits. A second transition forces a negative coefficient at every sufficiently large size. [Exact integer checks](extensions/walk/records/packed.log) give strictly positive coefficients through 18 sites.
* The [vacuum return theorem](extensions/return/README.md) detects zero density from one entry of a matrix power at each length. The normalized coefficients lie between zero and one. [Monotonicity](extensions/return/ReturnOrder.lean) at arbitrarily large lengths would prove a single transition. [Exact checks](extensions/return/records/packed.log) give decreasing profiles after the first two terms through 18 sites.
* The [negative coefficient positions](extensions/locus/README.md) divided by $4n^2$ converge to the full zero set in the variable $(1-2\alpha)/(1+\alpha)$. The last such position [determines $p$](extensions/locus/LocusEndpoint.lean). A single transition is [equivalent](extensions/locus/LocusDecision.lean) to the largest gap between consecutive negative coefficients being $o(n^2)$. This estimate remains open.
* A [test with two integer matrices](extensions/words/README.md) would imply a unit lower bound on the signed secant slope and hence a unique positive root. A finite list of vectors can certify the test for every product length. [Lean examples](extensions/words/ProductExamples.lean) cover one and two free bits. [Two larger families](extensions/rays/README.md) prove the all-word test in Lean at four and five sites. [A packed Lean proof](extensions/digits/README.md) checks the [793 generators](extensions/six/README.md) at six sites. The [finite calculations](extensions/words/records/integers.log) check bounded depths separately.

## Reading the proof

- **The new upper bound** comes from solving a nonlinear equation for the amplitudes of trial states. A single series supplies states at every length. The [point proof](extensions/certified/README.md) gives the residual, two inverse estimates and the convergence argument. The [perturbation proof](extensions/neighborhood/README.md) uses the strict slack in the estimates to move the endpoint.
- **The lower bound** starts with the [previous witness](checks/spin/README.md). A new [boundary correction](extensions/floor/README.md) extends it through $0.46013$. A [second witness](extensions/rise/RiseTotal.lean) covers the remaining interval. The [inequality in two couplings](Kitaev/Modulus.lean) gives the strict margin.
- **The earlier zero interval** uses the [least positive determinant root](Kitaev/Cut/Roots.lean) of a signed cut operator on $n$ free bits. At every size the first root is strictly greater than $49/500$. The proof [joins the estimates over consecutive intervals](verification/README.md#zero-density-at-all-lengths) and passes to the limit in $n$.
- **Possible returns to positive density** are constrained by variational estimates. Set $S(x)=\sqrt{2e(x)}$. If $S(x)\ge687/400000$ after a zero, then $x\ge0.460135(1+687/400000)$. The first fifteen [trial points](extensions/envelope/README.md) successively force $x$ to the right until it lies in the interval where the density vanishes. In particular $e(x)<1.474903125\cdot10^{-6}$ throughout $[p,1/2]$ by the [earlier theorem](extensions/results/B28Bounds.lean).
- **The finite sign tests** apply to cuts of $n+1$ sites. At every coupling in $[100000000/215073313,1/2)$ they give a [negative signed ground eigenvalue and nonsingularity through 503 sites](extensions/cut144/README.md). On $[50000/106383,1/2)$ the checks reach [2,662 sites](extensions/nine/README.md). These finite tests alone cannot locate a zero of the infinite-volume density.

The [determinant criterion](extensions/roots/README.md) identifies the first zero with the limit of the largest positive roots under $t\mapsto1/(2+t)$. The smallest positive roots similarly determine the left endpoint of the largest zero interval ending at $1/2$. The [two limits coincide exactly when the zero set is connected](Kitaev/Cut/Transitions.lean). A separate [periodic-ring criterion](extensions/single/README.md) uses ground-state amplitudes.

## Verify the proofs

Use the pinned Lean 4.38.0-rc2 and [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/3b556f815b813d7d43e156c4ffc2c07abb413ce0). From the project root on Linux, these quick checks need a SHA-256 utility and Python 3.11 or newer.

~~~sh
sha256sum --check --quiet verification/sources.sha256
python3 -B extensions/certified/quick.py
python3 -B extensions/certified/check.py --sources-only
~~~

For the full result, use Elan, Git and a Python environment with NumPy and python-flint. Allow ample RAM, disk space and CPU time. The full check can take days on one worker. The [proof guide](extensions/certified/README.md#reproduce-the-proof) describes the intermediate checks. Use a fresh work directory for each certificate.

~~~sh
lake exe cache get
LEAN_NUM_THREADS=1 nice -n 10 lake build Kitaev
nice -n 10 lake env python3 -B checks/theorem1.py --jobs 1
nice -n 10 lake env python3 -B extensions/floor/check.py --jobs 1
nice -n 10 lake env python3 -B extensions/rise/check.py --jobs 1
work=$(mktemp -d)
nice -n 10 lake env python3 -B extensions/certified/check.py --work "$work" --jobs 1 --bracket
nice -n 10 lake env python3 -B extensions/neighborhood/check.py --base certified --work "$work" --bracket
nice -n 10 lake env python3 -B extensions/interference/check.py --base certified --work "$work"
~~~

The [earlier proof](extensions/below/README.md#reproduce-the-proof) remains available. Both verifiers use distinct module names on case-insensitive file systems and generate UTF-8 sources with LF line endings. The [source tests](extensions/below/test_sources.py) cover name collisions, CRLF line endings and detection of modified inputs. See the [verification guide](verification/README.md) for the earlier numerical checks.

## Original preprint

The [original December preprint](output/pdf/kitaev-bound.pdf) and [LaTeX source](paper/kitaev-bound.tex) retain their original numbering. Theorem 1 there gives $0.4601<p\le500/1031$ and a uniform gap on the original zero interval. For $N\ge10^9$, its explicit gap bound is $6\cdot10^{-4}$. The new research note updates the density results. The numbered results in the table below refer to the original preprint.

### The paper and the Lean proof

[`Theory.KitaevPaper.theorem1`](checks/Theorem1.lean) states all of Theorem 1 for the explicit Pauli Hamiltonian. It uses `n + 3` to cover all ring lengths from three onward. The [log](verification/lean438/Theorem1.log) prints the statement and its axioms.

| Statement | Lean |
| --- | --- |
| Eqs. (1)–(3), periodic spin Hamiltonian | [`periodic_eq`](Kitaev/SpinModel.lean), [`spinH_pauli` and `sumGround_iff`](Kitaev/SpinTests.lean) |
| Theorem 1 of the new note | [`Theory.B28.bounds`](extensions/results/B28Bounds.lean) |
| Theorem 1 of the original paper | [`theorem1`](checks/Theorem1.lean) |
| Positive density through $0.460135$ | [`Theory.SpinRise.covered`](extensions/rise/RiseTotal.lean) |
| Positive density through $0.46013$ | [`Theory.SpinAdvance.covered`](extensions/floor/FloorTotal.lean) |
| Positive density through $0.4601$ | [`KitaevSpin46010.covered`](checks/spin/lean/Bound46010.lean) |
| Theorem A | [`KitaevCut.density_zero`](Kitaev/Cut/Link.lean) |
| Theorem B | [`KitaevCut.square_lower`](checks/cut/lean/Zero.lean), from [`chain_lower`](Kitaev/Cut/Final.lean) |
| Zero density on $[500/1031,1/2]$ | [`KitaevCut.density_zero_range`](checks/cut/lean/Zero.lean) |
| Earlier extension to $[125/258,1/2]$ | [`KitaevCut.Wide.zero`](extensions/interval/Interval.lean) |
| Zero density on $[250/517,1/2]$ | [`KitaevCut.Count.Reach.zero`](extensions/count/ReachInterval.lean) |
| Zero density on $[5000/10353,1/2]$ | [`KitaevCut.Count.Depth.zero`](extensions/depth/DepthInterval.lean) |
| Zero density on $[50000/103553,1/2]$ | [`KitaevCut.Count.Lift.zero`](extensions/lift/LiftInterval.lean) |
| Zero density on $[500/1039,1/2]$ | [`KitaevCut.Count.Band.zero`](extensions/band/BandBracket.lean) |
| Zero density on $[250/521,1/2]$ | [`KitaevCut.Count.Arc.zero`](extensions/arc/ArcBracket.lean) |
| Zero density on $[100/209,1/2]$ | [`KitaevCut.Count.Peak.zero`](extensions/peak/PeakBracket.lean) |
| Zero density on $[250/523,1/2]$ | [`KitaevCut.Count.Field.zero`](extensions/field/FieldBracket.lean) |
| Zero density on $[500/1047,1/2]$ | [`KitaevCut.Count.Localized.zero`](extensions/localized/LocalizedBracket.lean) |
| Zero density on $[125/262,1/2]$ | [`KitaevCut.Count.Twin.zero`](extensions/twin/TwinBracket.lean) |
| Zero density on $[8000/16801,1/2]$ | [`KitaevCut.Count.Balance.zero`](extensions/balance/BalanceBracket.lean) |
| Density below $1.95\cdot10^{-22}$ just below $0.47$ | [`KitaevCut.Trial.precise`](extensions/precision/PrecisionBound.lean) |
| Density below $2.27\cdot10^{-16}$ just below $0.47$ | [`KitaevCut.Trial.small`](extensions/trial/TrialBound.lean) |
| Density after the first zero | [`KitaevCut.Trial.Envelope.first_zero`](extensions/envelope/EnvelopeBound.lean) |
| Improved bounds on the first zero | [`KitaevCut.Count.Front.bracket`](extensions/front/FrontBracket.lean) |
| Negative sign and nonsingularity through 503 sites for $100000000/215073313\le\alpha<1/2$ | [`KitaevCut.Count.Lift.Finite144.couplings503`](extensions/cut144/Cut144.lean) |
| Squared cut charge at least $1.922\cdot10^{-5}I$ at $0.465$ through 503 sites | [`KitaevCut.Count.Lift.Finite144.at465`](extensions/cut144/Cut144.lean) |
| Negative sign and nonsingularity through 503 sites for $10000000/21483937\le\alpha<1/2$ | [`KitaevCut.Count.Lift.Finite138.couplings503`](extensions/cut138/Cut138.lean) |
| First determinant root through 2,662 sites at $0.47$ | [`KitaevCut.Count.Lift.sizes_nine`](extensions/nine/Nine047.lean) |
| First determinant root through 2,480 sites at $0.47$ | [`KitaevCut.Count.Lift.sizes_reach`](extensions/reach/Reach047.lean) |
| First determinant root through 2,255 sites at $0.47$ | [`KitaevCut.Count.Lift.sizes_large`](extensions/large/Large047.lean) |
| Fourth-order criterion through 2,242 sites | [`KitaevCut.Count.Lift.square2242`](extensions/step/Step047.lean) |
| Cubic inequality through 2,227 sites | [`KitaevCut.Count.Lift.square2227`](extensions/scale/Scale047.lean) |
| Cubic inequality through 755 sites | [`KitaevCut.Count.Lift.square755`](extensions/wide/Wide047.lean) |
| Proposition 2, limit and finite-size error | [`pauli_estimates`](Kitaev/SpinBase.lean) |
| Proposition 3, analytic lower bound | [`density_ge_pi`](Kitaev/Analytic.lean) |
| Proposition 4, density from a local inequality | [`density_margin`](Kitaev/Quantitative.lean) |
| Theorem C | [`KitaevGap.Tables.chain_all`](checks/gap/lean/ChainRange.lean), from [`chain_lower`](Kitaev/Gap/Final.lean) |
| Theorem 5 | [`KitaevGap.uniform_gap_range` and `gap_large`](checks/gap/lean/UniformGap.lean), from [`window` and `gap_of_window`](Kitaev/Gap/RingMain.lean) |
| Exact periodic energy from single occupations | [`Ring.Single.energy_by_mass`](extensions/single/RingWeight.lean) |
| Equivalent comparison between couplings | [`Ring.Single.interval_iff`](extensions/single/RingComparison.lean) |
| Theorem 6, finite energy, multiplicity and momentum | [`finite_doublet`](Kitaev/PeriodicDoublet.lean), [`endpoint_doublet`](Kitaev/Endpoint.lean) and [`rotation_ground`](Kitaev/GroundMomentum.lean) |
| Small rings | [`doublet_all` and `remove_cutoff`](Kitaev/CompactGap.lean) |
| Theorem 7, excitation energy and density | [`periodic_gap_bound`, `excitation_below`, `scaled_gapless`, `gapless`, `restored_of_scaled_gap` and `restored_of_gap`](Kitaev/Gapless.lean) |
| Theorem 8, exponentially small energy | [`energy_of_gap`](Kitaev/Exponential.lean), [`energy_range` and `energy_large`](checks/gap/lean/UniformGap.lean) |

## Main Lean statements

[SpinModel](Kitaev/SpinModel.lean) expresses the charge, Hamiltonian and ground-state predicate using only Pauli spin matrices. It proves equivalence with the [original periodic model](Kitaev/Model.lean) at each finite length. [SpinTests](Kitaev/SpinTests.lean) identifies the explicit Pauli Hamiltonian, including the parity sign on the closing bond. [SpinEstimate](Kitaev/SpinEstimate.lean) proves the uniform error bound $\sqrt{2}\alpha/N$ per site. [Reduced](Kitaev/Reduced.lean) and [Sound](checks/spin/lean/Sound.lean) prove that the reduced integer tests imply positivity throughout a closed interval.

For the lower bound, [SpinBase](Kitaev/SpinBase.lean) joins four overlapping intervals. [Bound46001](checks/spin/lean/Bound46001.lean) joins four more through $0.46001$. [Bound46010](checks/spin/lean/Bound46010.lean) adds the fifteen-site witness on $[0.46001,0.4601]$. Its `pauli` theorem applies the bound to any sequence of finite-ring ground energies. The optional [Bound46004](checks/spin/lean/Bound46004.lean) checks a second fourteen-site witness on the overlap.

For the upper bound, [Link](Kitaev/Cut/Link.lean) proves Theorem A. [Range](Kitaev/Cut/Range.lean) interpolates between certificates at two couplings. [Pairs](Kitaev/Cut/Pairs.lean), [Level](Kitaev/Cut/Level.lean) and [Top](Kitaev/Cut/Top.lean) treat neighboring blocks, one doubling and all larger scales. [Final](Kitaev/Cut/Final.lean) puts them together. [Zero](checks/cut/lean/Zero.lean) applies the result to the stored certificates.

For the gap, [Kitaev/Gap](Kitaev/Gap) contains the same steps for chains with a domain wall. [RingLow](Kitaev/Gap/RingLow.lean), [Refl](Kitaev/Gap/Refl.lean), [Trans](Kitaev/Gap/Trans.lean) and [RingWin](Kitaev/Gap/RingWin.lean) carry the bound over to the ring, and [RingMain](Kitaev/Gap/RingMain.lean) combines them. [AtHalf](Kitaev/Gap/AtHalf.lean) proves the gap at $\alpha=1/2$. [UniformGap](checks/gap/lean/UniformGap.lean) applies the result to the stored certificates.

## How the proofs work

Let $P_j$ denote a product of Pauli $Z$ operators on sites strictly before $j$. Number the sites from zero. In the [spin formulation](Kitaev/SpinModel.lean) the periodic charge and Hamiltonian are

$$
Q_N=(1-\alpha)\sum_{j=0}^{N-1} P_jX_j+
\alpha\sum_{j=1}^{N-1} P_{j-1}X_j+\alpha X_0Z_{N-1},
\qquad H_N=Q_N^2/2.
$$

The last term implements the periodic fermionic boundary condition. Deleting just this link retains both end linear terms. The earlier auxiliary open charge retained only the left one. The different cut conventions have the same limiting energy per site.

Equivalently put $J_j=-X_jX_{j+1}$ for $j<N-1$ and $J_{N-1}=P_NX_{N-1}X_0$. With $j+1$ read modulo $N$, [the Pauli Hamiltonian](Kitaev/SpinTests.lean) for $N\ge3$ is

$$
H_N=\sum_{j=0}^{N-1}\left[\frac{(1-\alpha)^2+\alpha^2}{2}I+
\alpha(1-\alpha)(Z_j-J_{j+1})-\alpha^2 Z_j J_{j+1}\right].
$$

### Upper bound

Write $g=(1-\alpha)/\alpha=1+\varepsilon$. Fix the last spin of an open chain in an eigenstate of $X$. In a suitable basis the charge on the remaining $n$ sites is then $\pm\alpha(D_n+T_n+\prod_iL_i)$. Here $T_n$ flips the first bit, $L_i=1-2x_i$ and $D_n$ is a [signed charge](Kitaev/Cut/Cube.lean) with

$$
D_n^2=1+\sum_{k=0}^{n}\big[(g-L_{k-1})^2-2(g-L_{k-1})J_k\big].
$$

Here $L_{-1}=1$, and $J_k$ flips the bits $k$ and $k+1$ as far as they exist. All entries off the diagonal are nonpositive. If $D_n^2\ge\kappa>\varepsilon^2/4$ for every $n$, the positive ground vector of $D_n^2$ is a trial state whose total energy stays bounded as the chain grows. So the energy per site tends to zero. [Link](Kitaev/Cut/Link.lean) proves this step.

It remains to bound a matrix with nonpositive off-diagonal entries from below, uniformly in $n$. At a run of twelve empty sites the chain [falls apart](Kitaev/Cut/Cut.lean) into two chains. Local matrix inequalities show that a block with few empty runs costs energy and that it is cheap to localize on one run. Tables then combine neighboring blocks, and eight doublings lead to a [closed form](Kitaev/Cut/Tail.lean) that survives all further doublings.

### The gap

Put $L_j=-Z_j$ and call the site $j$ empty if $L_j=1$. If an odd number of sites is occupied, the chain between two runs of empty sites contains a domain wall. The method of the upper bound shows that [every such chain](Kitaev/Gap/Final.lean) has at least a fixed energy. So an eigenvector of low energy in the sector with odd occupation [has few empty runs](Kitaev/Gap/RingLow.lean).

A [reflection of the ring](Kitaev/Gap/Refl.lean) exchanges $L_j$ with $J_{-1-j}$ and one parity sector with the other. In the other sector there are therefore few runs of bonds with $J=1$. But [every state of low energy](Kitaev/Gap/RawI.lean) has many runs of one of the two kinds, and the charge, which maps one sector to the other, [hardly changes their number](Kitaev/Gap/Trans.lean). For $N\ge10^9$ these statements leave [no eigenvalue](checks/gap/lean/RingRange.lean) between $2\cdot10^{-5}$ and $6.2\cdot10^{-4}$.

At $\alpha=1/2$ the two ground states are product states, and for $N>512$ [all other energies](Kitaev/Gap/AtHalf.lean) are at least $1/60$. The eigenvalues move continuously with the coupling and [cannot cross the window](Kitaev/Gap/Count.lean). So exactly two of them stay below it on the whole interval.

### Lower bound

A four-site spin test proves positivity on $[0,0.44]$. Larger blocks extend the interval by pairing the charge with an odd operator. A difference of two translates of a boundary operator improves the local inequality and cancels in the sum over blocks. For the longest blocks this correction removes a site from the test. The remaining operator commutes with the last spin flip and parity. These symmetries exchange the two sectors of the last flip, halving the matrix order once more. The [certificate guide](checks/spin/README.md) gives the complete list of intervals.

[Block](Kitaev/Block.lean) and [Witness](Kitaev/Witness.lean) turn the local inequality into positive bulk energy. [Packing](Kitaev/Packing.lean), [Check](Kitaev/Check.lean) and [Verify](Kitaev/Verify.lean) justify the finite tests. [Six](Kitaev/Six.lean) and [Seven](Kitaev/Seven.lean) contain the original six- and seven-site certificates. The [analytic estimate](Kitaev/Analytic.lean) covers $\alpha<\pi/(\pi+4)$ without any certificate.

## Paper and attribution

The [15-page research note](output/pdf/B28-strict-bracket.pdf) uses the [Typst source](paper/B28-strict-bracket.typ), Lato and Libertinus Serif. The PDF was built with the Python typst package 0.15.2 and the Typst 0.15.1 engine. To rebuild it from the project root, run

~~~sh
typst compile --no-pdf-tags paper/B28-strict-bracket.typ output/pdf/B28-strict-bracket.pdf
~~~

The [earlier ten-page note](output/pdf/B28-below.pdf) has [Typst source](extensions/below/B28-below.typ). It uses Typst 0.15.2, Lato and Libertinus Serif. To rebuild it, run

~~~sh
typst compile --no-pdf-tags extensions/below/B28-below.typ output/pdf/B28-below.pdf
~~~

Brett Kuprel directed the project. OpenAI Codex (GPT-6) assisted with the new arguments, certificates, Lean proofs, verification, writing and submission.

The [six-page research note](output/pdf/B28-lean.pdf) has [Typst source](extensions/results/B28-lean.typ). To reproduce it with Typst 0.15.1, Lato and Libertinus Serif installed, run

~~~sh
typst compile extensions/results/B28-lean.typ output/pdf/B28-lean.pdf
~~~

OpenAI Codex (GPT-6) assisted with the new proof arguments, certificate searches, Lean code, numerical checks, literature search, writing and submission. The original preprint records the contributions to the earlier results.

To reproduce the original preprint with TeX Live, run these commands from the project root. The figures are already included.

~~~sh
mkdir -p output/pdf
cd paper
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=../output/pdf kitaev-bound.tex || exit 1
done
cd ..
~~~

To build the paper with [Tectonic](https://tectonic-typesetting.github.io/), run

```sh
cd paper
tectonic --outdir ../output/pdf kitaev-bound.tex
```

To regenerate both figures, run `python3 paper/spin_figure.py` from the project root with ReportLab 4.4.4.

Brett Kuprel directed the project. Anthropic Claude Fable 5.2 assisted with the initial analytic lower bound and its Lean formalization. OpenAI Codex Astra 6.3 developed the thermodynamic-limit and local-witness arguments, searched for certificates, developed the first upper-bound proof and drafted the initial text. OpenAI Codex (GPT-6) assisted with the spin formulation, the search, verification and writing. Anthropic Claude Opus 5.6 developed the proofs of zero density and of the uniform gap on $[500/1031,1/2]$ and their Lean formalization. The paper includes a disclosure of these contributions. It has not been peer reviewed.

See [CITATION.cff](CITATION.cff) for citation details.
