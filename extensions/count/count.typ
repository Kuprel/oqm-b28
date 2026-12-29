#set document(date: none, title: "Counting empty runs in the interacting Kitaev chain")
#let ink = rgb("#142f45")
#let sea = rgb("#006a63")
#let gray = rgb("#486071")
#let linecolor = rgb("#b9d2d0")
#let sans(body) = text(font: "Lato", body)
#let tag(body) = text(font: "Lato", fill: sea, weight: "bold", size: 9pt, tracking: 0.6pt, body)
#set page(paper: "a4", margin: (left: 23mm, right: 23mm, top: 24mm, bottom: 22mm),
  header: context [
    #tag[OPEN QUANTUM PROBLEMS  /  B28] #h(1fr)
    #text(font: "Lato", fill: gray, size: 9pt)[Supplementary note · Interacting Kitaev chain]
    #v(2pt)
    #line(length: 100%, stroke: 0.6pt + linecolor)
  ],
  footer: context [
    #line(length: 100%, stroke: 0.6pt + linecolor)
    #v(3pt)
    #text(font: "Lato", size: 9pt, fill: gray)[Zero density down to 250/517 #h(1fr) #counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 11.2pt, fill: ink, lang: "en")
#set par(leading: 0.60em, spacing: 0.78em, justify: true)
#show heading: it => block(above: 17pt, below: 9pt, text(font: "Lato", size: 13pt, fill: sea, it.body))
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#let title(body) = block(above: 0pt, below: 13pt, text(font: "Lato", weight: "bold", size: 22pt, fill: ink, body))
#let boxeq(body) = block(width: 100%, fill: rgb("#eef6f5"), inset: (x: 12pt, y: 10pt),
  stroke: (left: 2pt + sea), above: 10pt, below: 11pt, body)

#title[Counting empty runs in the \ interacting Kitaev chain]
For the periodic supersymmetric Kitaev chain let $e(alpha)$ be the limiting ground energy per site and $p$ its first zero on $[0,1/2]$. No assumption about a unique transition is needed.

#boxeq[
  #tag[RESULT]
  $ 0.4601 + 2 dot 10^(-28) < p <= frac(250,517) < 0.48356,
    quad e(alpha)=0 quad "for" quad frac(250,517) <= alpha <= frac(1,2). $
]

The preprint proved zero density from $500/1031 approx 0.484966$ to $1/2$. The first extension reached $125/258 approx 0.484496$. The new proof reaches $250/517 approx 0.483559$. The uniform gap bound still starts at $500/1031$. Whether #box[$p<0.47$] and whether the zeros form an interval remain open.

= 1  /  Two bounds on the signed charge
Set $epsilon=1/alpha-2$. If $T_n$ flips the first of $n$ bits and $T_0=I$, the signed charge satisfies
$ D_0(epsilon) = epsilon - 1, quad
  D_(n+1)(epsilon) = mat(D_n(epsilon), epsilon I; epsilon I, -D_n(epsilon)-2T_n). $
Each bound $D_n(epsilon)^2 >= kappa I$ holds at every length. The last column gives the largest threshold needed for zero density over the indicated interval.

#block(above: 10pt, below: 12pt)[
#set text(size: 10.5pt)
#table(columns: (1.6fr, 1fr, 1.2fr, 1.3fr), align: (left, center, center, center),
  stroke: none, inset: (x: 5pt, y: 7pt), fill: (x,y) => if y == 0 {rgb("#eaf0f4")},
  [#sans[*Interval for*] $epsilon$], [#sans[*Proved*] $kappa$], [#sans[*Threshold*]], [#sans[*Maximum*]],
  [$(0,31/500]$], [$1/1000$], [$epsilon^2/4$], [0.000961],
  table.hline(stroke: 0.5pt+linecolor),
  [$[31/500,33/500]$], [$9/1000$], [$epsilon^2/4$], [0.001089],
  table.hline(stroke: 0.5pt+linecolor),
  [#text(fill: sea)[$[33/500,17/250]$]], [$1/4096$], [$epsilon^3/16$], [0.000019652],
  table.hline(stroke: 0.5pt+linecolor))
]
The first row is Theorem B. Theorem A applies to the first two rows. The last bound falls below $epsilon^2/4$ at $17/250$, so this step uses the cubic criterion. Its key inequality is $epsilon^4/4 < kappa(kappa + 4epsilon)$, which follows from $0<epsilon$ and $epsilon^3/16 <= kappa$. The sign induction then gives a unit trial vector of squared charge at most one at every length. The comparison with the open chain gives zero energy density. Finally $1/(2+17/250)=250/517$.

= 2  /  Covering the continuum
We check local matrix inequalities at $epsilon=0.062,0.066,0.068$. On each intervening interval we use a common set of energy and noise constants. Interpolating at fraction $t$ costs $L t(1-t)$ in each inequality. The available endpoint margins $A,B$ cover this cost for all $0<=t<=1$ exactly when $A,B>=0$ and $L<=(sqrt(A)+sqrt(B))^2$. For $0<t<1$, divide by $t(1-t)$ and minimize $A/t+B/(1-t)$. The equivalent test $L<=A+B$ or $(L-A-B)^2<=4 A B$ uses rational arithmetic.

#block(width: 100%, above: 10pt, stroke: (top: 0.5pt+linecolor), inset: (top: 7pt))[
  #tag[FINITE CHAINS] \
  Every positive root $r$ of $det D_n$ satisfies both size-dependent exclusions
  $ r >= max(33/500 + sqrt(9/(1000(n+1))), 17/250 + 1/(64 sqrt(n+1))). $
  The first term is larger through $n=1568$ and the second is larger thereafter.
]

#pagebreak()
#title[The first block estimate]
= 3  /  Keeping the exact count
A block tests 800 starting positions for a run of 12 empty sites. Its content is the fraction of successful tests. Overlaps are allowed. Each test has value zero or one, so the content is $y_k=k/800$ for some $k in \{0, dots.c, 800\}$. The later steps still use 200 cells. We keep the exact count in the left block until we have evaluated its first estimate.

For the decision function $s$ of Appendix B, we bound $s(y_k)^2$ separately at every count. Choose $0<=u_k<=1$ with dyadic denominator $2^24$. Set
$ g_0(u) = (1-u^2)/(1+u^2), quad g_1(u) = (2u)/(1+u^2). $
We check $s(y_k)^2 <= mu k g_0(u_k)^2$ at each count and $abs(u_(k+1)-u_k)<= L/800$ at each adjacent pair. Starting with the largest admissible dyadic value at each count, we sweep forward and backward, lowering each value just enough to enforce the slope limit. Decreasing $u_k$ preserves the payment inequality.

The energy argument also needs a bound on the change of the envelope. Extend the samples by clipping $max_k (u_k-L abs(y-y_k))$ to $[0,1]$. This agrees with every sample by the adjacent inequalities and has Lipschitz constant $L$. Since $g$ has unit length and
$ norm(g(u)-g(v))^2 = (4(u-v)^2)/((1+u^2)(1+v^2)) <= 4(u-v)^2, $
the squared variation of the composed envelope is bounded by $4L^2(y-z)^2$. The bound on $s(y_k)^2$ is needed only at the samples.

= 4  /  From counts to all lengths
For each count $k$ and right cell $j$ the estimate is smallest at the upper endpoint $(j+1)/200$. With energy constants $E,w_2,d$, positive factor $G$, and localization cost $ell_k$, the first table must satisfy
$ G V_0(i,j) <= s(y_k)^2 ( E (199-j)/200 - w_2 - d(800-(k+1)/2)) - ell_k. $
Divide by $G$ and round the intercept down and the magnitude of the slope up. For row $i$, take the minimum over counts with $min(floor(k/4),199)=i$. The last row includes $k=800$. Each of the two computations checks $801 times 200$ comparisons before doubling begins.

#block(above: 10pt, below: 12pt)[
#set text(size: 10.5pt)
#table(columns: (1fr, 1fr, 1.2fr, 1fr, 1.25fr), align: (left, center, center, center, center),
  stroke: none, inset: (x: 4pt, y: 7pt), fill: (x,y) => if y == 0 {rgb("#eaf0f4")},
  [#sans[*End*] $epsilon$], [#sans[*Doublings*]], [#sans[*Final fit*]], [#sans[*Tail cost*]], [#sans[*Remainder*]],
  [$33/500$], [14], [$1534/2^17$], [$1/375$], [$>9/1000$],
  table.hline(stroke: 0.5pt+linecolor),
  [$17/250$], [20], [$80/2^17$], [$1/2850$], [$>1/4096$],
  table.hline(stroke: 0.5pt+linecolor))
]
Each successive tail loss is at most $3/4$ of the preceding bound. The table charges the entire geometric series. The direct bound $1-12epsilon$ covers $n<=5$ and the short-chain certificate covers $6<=n<=1000$. The doubling and tail argument handles all larger sizes.

#block(width: 100%, above: 10pt, stroke: (top: 0.5pt+linecolor), inset: (top: 8pt))[
  #set text(size: 9.8pt, fill: gray)
  #tag[VERIFICATION] #h(3pt) See B. Kuprel, _Two-sided bounds on supersymmetry restoration in the interacting Kitaev chain_, Theorems A and B and Appendices A and B. The supplement in #raw("extensions/count") includes the Lean proofs, 974 new matrix tests, table data and an independent exact arithmetic check.
]
