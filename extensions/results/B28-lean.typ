#set document(date: none, title: "Lean-verified bounds for supersymmetry restoration in the interacting Kitaev chain", author: "Brett Kuprel", keywords: ("B28", "Supersymmetry", "Kitaev chain"))
#let ink = rgb("#142f45")
#let sea = rgb("#006a63")
#let gray = rgb("#455f72")
#let pale = rgb("#edf6f4")
#let rule = rgb("#b5cfcd")
#let gold = rgb("#955312")
#let sans(x) = text(font: "Lato", x)
#let tag(x) = text(font: "Lato", fill: sea, weight: "bold", size: 9.2pt, tracking: 0.6pt, x)
#let small(x) = text(font: "Lato", size: 10.1pt, fill: gray, x)
#let lead(x) = text(font: "Lato", size: 11pt, fill: sea, weight: "bold", x)
#let key(body) = block(width: 100%, fill: pale, inset: (x: 12pt, y: 10pt), stroke: (left: 2pt + sea), above: 10pt, below: 11pt, body)
#let ruleline() = line(length: 100%, stroke: 0.6pt + rule)
#let note(body) = block(width: 100%, above: 10pt, inset: (top: 7pt), stroke: (top: 0.5pt + rule), small(body))
#let sub(t) = block(above: 13pt, below: 8pt, text(font: "Lato", weight: "bold", size: 12pt, fill: sea, t))
#set page(paper: "a4", margin: (left: 23mm, right: 23mm, top: 24mm, bottom: 22mm),
  header: context [
    #tag[OPEN QUANTUM PROBLEMS  /  B28] #h(1fr) #small[Version 1.7.0  ·  29 December 2026]
    #v(2pt)
    #ruleline()
  ],
  footer: context [
    #ruleline()
    #v(2pt)
    #small[Brett Kuprel #h(6pt) / #h(6pt) Supersymmetry restoration in the Kitaev chain]
    #h(1fr)#text(font:"Lato", weight:"bold", fill:sea, size:9.5pt)[#counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 13.0pt, fill: ink, lang: "en")
#set par(leading: 0.77em, spacing: 0.91em, justify: true)
#show heading: it => block(above: 0pt, below: 13pt, text(font: "Lato", size: 18pt, fill: ink, it.body))
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#show link: set text(fill:sea)
#show raw: set text(size:9.8pt)
#let divisions(cols,..items) = align(center,table(columns: cols, align:left+horizon, stroke:none,
  fill:(x,y)=> if y==0 {rgb("#dcefeb")} else if calc.even(y) {rgb("#f2f6f8")},
  inset:(x:7pt,y:5pt),..items))
#let lab(x)=text(size:9.5pt,font:"Lato",weight:"bold",x)
#let diagram() = {
  set text(font:"Lato", size:9.5pt)
  block(width: 100%, height: 64pt, above: 8pt, below: 8pt, {
    // Linear scale on [0.45,0.50]. Endpoint labels use directed rounding.
    let u(x) = (x - 0.45) / 0.05 * 100%
    let start = u(0.460135)
    let stop = u(500/1049)
    place(top+left,dy:22pt,rect(width:start,height:8pt,fill:ink))
    place(top+left,dx:start,dy:22pt,rect(width:stop - start,height:8pt,fill:rgb("#dba761")))
    place(top+left,dx:stop,dy:22pt,rect(width:100% - stop,height:8pt,fill:sea))
    place(top+left,dx:0.2%,[Positive])
    place(top+left,dx:start+1%,text(fill:gold)[Possible first zero])
    place(top+left,dx:stop+1%,text(fill:sea,weight:"bold")[Zero energy density])
    for x in (0.45,0.460135,500/1049,0.5) {
      place(top+left,dx:u(x),dy:20pt,line(angle:90deg,length:16pt,stroke:0.65pt+ink))
    }
    place(top+left,dy:40pt,[0.45])
    place(top+left,dx:start - 22pt,dy:40pt,[0.460135])
    place(top+left,dx:stop - 21pt,dy:40pt,[500/1049])
    place(top+right,dy:40pt,[0.50])
  })
}
#let home = "https://github.com/Kuprel/oqm-b28"
#let code(file, label) = link(home + "/blob/v1.7.0/" + file, label)
#let result = "extensions/results/B28Bounds.lean"
#block(above:0pt,below:15pt,text(font:"Lato",weight:"bold",size:22pt,fill:ink, hyphenate:false)[Lean-verified bounds for supersymmetry\ restoration in the interacting Kitaev chain])
#sans[*Brett Kuprel*] #h(1fr) #small[Stanford University]
#v(2pt)
#small[Research note  ·  29 December 2026 #h(1fr) #link("https://openquantumproblems.com/p/B28")[Open Quantum Problems B28]]
#v(7pt)
#lead[Abstract.] We narrow the interval containing the first zero of the ground energy density of the periodic supersymmetric Kitaev chain. The proof combines a fifteen-site lower bound with uniform estimates on a sequence of cut Hamiltonians. A separate family of trial states bounds the height of any return to positive density. Lean checks the theorems and the numerical certificates used here.

#key[
  #lead[Theorem 1.] Write $E_N(alpha)$ for the ground energy on $N$ sites. The limit $e(alpha)=lim_(N->infinity) E_N(alpha)/N$ exists and is continuous on $[0,1/2]$. Its first zero $p$ satisfies
  $ 0.460135 + 2 dot 10^(-28) < p <= 500/1049 < 0.47664443. $
  The density exceeds $10^(-55)$ on $[0,0.460135]$ and vanishes on $[500/1049,1/2]$. Throughout $[p,1/2]$ it satisfies
  $ e(x)<1.474903125 dot 10^(-6). $
]
#diagram()
#small[Figure 1. The first zero lies in the amber interval, with the left endpoint excluded. The figure shows the part of the coupling range above 0.45.]

#sub[What happens just below 0.47?]
At $u=50000/106383=0.47-1/10638300$ we obtain
$ 0 <= e(u) < 1.95 dot 10^(-22). $
This upper bound permits a small positive value. The finite sign tests at $u$ reach 2,662 cut sites. The results here leave two questions open. Does $p<0.47$? Can the density become positive again after its first zero?

#note[The main statement is #code(result)[`Theory.B28.bounds`]. The statements #code(result)[`cuts503` and `cuts2662`] use finite cut charges. Pages 2–5 outline the proofs. Page 6 lists the sources and verification commands.]

#pagebreak()
= 1   The periodic model and the lower bound
For $N>=3$ use Pauli matrices $X_i,Z_i$ at sites $i=0,dots,N-1$ and put $P_i=product_(j<i) Z_j$. In the convention of the original preprint [3], the charge and Hamiltonian are
$ Q_N(alpha)&=(1-alpha)sum_(i=0)^(N-1)P_i X_i+alpha sum_(i=1)^(N-1)P_(i-1)X_i+alpha X_0 Z_(N-1), \
  H_N(alpha)&=1/2 Q_N(alpha)^2, quad E_N(alpha)=min "spec" H_N(alpha). $
This is the periodic fermion chain of [1, 2]. The last term retains the link across the cut. The #code("Kitaev/SpinTests.lean")[Pauli formulation] identifies the density with the limit of $E_N/N$ and gives $abs(E_N-N e)<=sqrt(2)alpha$. We use $0<=alpha<=1/2$ throughout. The preceding upper bound on $p$ was $500/1031$, about $0.485$.

#sub[From a local inequality to positive density]
Set $R_N=Q_N-alpha X_0 Z_(N-1)$ and $[R,A]_+=(R A+A R)/2$. The proof in [3] gives $e>10^(-55)$ through $0.4601$. Two new intervals have endpoints $a_0=0.4601$, $a_1=0.46013$ and $a_2=0.460135$.

#key[
For each interval, fix one real symmetric operator $A$ on fifteen sites that anticommutes with $P_15$, $P_14$ and $X_0$. At the two endpoints verify
$ [R_15,A]_+ + Y ⊗ I-I ⊗ Y >= I $
in the positive semidefinite order. The fourteen-site boundary term $Y$ may differ between the two endpoints.
]

Interpolate $Y$ linearly. The inequality holds throughout the interval because $R_15$ is affine. On $m+14$ sites let $S_m$ be the sum of $m$ translates of $A$, each prefixed by the product of $Z$ on preceding sites. The anticommutation identities cancel terms outside the block. The boundary terms telescope, so
$ [R_(m+14),S_m]_+ >= (m-2 norm(Y)) I. $
Disjoint translates anticommute. At most $29m$ ordered pairs contribute to $S_m^2$, hence $norm(S_m^2)<=29m V^2$ for $V>=norm(A)$. Expand the square of $R_(m+14)-S_m/(29V^2)$, divide by twice the length and pass to the limit. The boundary contribution vanishes. The coefficient bounds on the two fifteen-site witnesses give
$ e(alpha)>=1/(58 V^2)>10^(-55), quad V=32768 dot 3 dot 2^71. $

#note[The #code("extensions/floor/FloorTotal.lean")[first extension] changes the boundary. The #code("extensions/rise/RiseTotal.lean")[second] also changes the witness. After symmetry reduction, Lean checks 8,192 rows at each new endpoint.]

#pagebreak()
= 2   Reading the transition from finite cuts
For $0<alpha<1/2$ put $epsilon=1/alpha-2$. A cut with $n+1$ sites has $n$ free bits. Its signed charge is the real symmetric matrix
$ D_0=epsilon-1, quad D_(n+1)=mat(D_n, epsilon I; epsilon I, -D_n-2 T_n), $
where $T_0=1$ and $T_(n+1)=X ⊗ I_(2^n)$. The least eigenvalue of $D_n^2$ is simple. Its normalized positive eigenvector is also an eigenvector of $D_n$. Write $s_n$ for that signed eigenvalue.

#key[
  #lead[Theorem 2.] Let $a_n$ and $b_n$ be the smallest and largest positive roots of $det D_n$. Both decrease strictly with $n$. With $a=inf_n a_n$ and $b=inf_n b_n$,
  $ p=1/(2+b), quad [1/(2+a),1/2] $
  give, respectively, the first zero and the largest interval of zeros ending at $1/2$. Thus a single transition is equivalent to $a=b$.
]

#sub[Why the sign matters]
At fixed $0<epsilon<1$, the sequence $s_n$ increases strictly. If every sign is negative, $epsilon-1<=s_n<0$ gives trial energies bounded independently of length. Thus the density vanishes.

Conversely, a nonnegative sign gives a strictly positive sign $s_m$ at some size. Let $v$ be the positive unit ground vector there and $c=min_i v_i^2>0$. The #code("Kitaev/Cut/Doubling.lean")[doubling argument] begins with $W=v v^top$ and joins two copies using a middle bit. The new witness is
$ W'=W ⊗ X ⊗ I+I ⊗ Z ⊗ W. $
The terms anticommute, doubling the lower bound on the diagonal of the square. A duality exchanging the ends controls the two boundary errors on the positive ground vector. Iteration gives $(m+1)e(alpha)>=alpha^2 s_m^2 c/2>0$.

#sub[Passing to the limit]
Each finite root gives a zero mode, and the boundary comparison then bounds the density at that coupling by a constant times $1/(n+1)$. Continuity gives zeros at the limiting endpoints. Outside the extreme finite roots the signs are fixed. The #code("Kitaev/Cut/Transitions.lean")[transition proof] combines these observations with strict growth to identify both endpoints. Showing that $b_n-a_n$ tends to zero would settle the interval question. The other target, $p<0.47$, is equivalent to $b>6/47$. A strict inequality $b_n>6/47$ at each finite size allows equality in the limit, so a uniform margin matters.

#note[See the #code("extensions/roots/README.md")[proof guide] for the sign criterion, the duality calculation and equivalent tests for both parts of B28.]

#pagebreak()
= 3   A bound for every cut length
The original upper bound in [3] used $epsilon<=31/500$. The new proof reaches $49/500$. To extend a known exclusion interval, we certify a positive lower bound on $D_n^2$ at every intermediate parameter and every length. This excludes determinant roots between the old and new endpoints.

#sub[The last interval]
The preceding estimate gives $a_n>12/125$ for every $n$. The #code("extensions/interval98/Interval98Bracket.lean")[final step] proves
$ D_n(epsilon)^2 >= 1/7000 I quad (12/125<=epsilon<=49/500, quad n>=0). $
Consequently $a_n>49/500$ for every $n$ and $a>=49/500$. Theorem 2 gives $e=0$ on $[500/1049,1/2]$, including the left endpoint.

The cut estimates distinguish parts of a word by counting runs of empty sites. The cost of a bit flip depends on how far the two counts lie from the point where the choice of cut changes. Estimating that cost locally reduces the error paid at each doubling. The final interval uses two boundary corrections and a common coefficient in the bound for the squared counts.

#divisions((2.4fr,1fr),
  [#lab[Quantities checked in the last extension]], [#lab[Count]],
  [Energy matrices per endpoint], [584],
  [Matrices controlling flips per endpoint], [$3 times 206$],
  [Norm estimates and pairs of counts], [801 and 10,322],
  [Initial inequalities], [160,200],
  [Levels of doubling before the tail estimate], [20],
)
After the last level, the estimate for all remaining costs leaves
$ 243/131072 - 1/2048 = 179/131072 > 1/7000. $

#sub[What finite tests add]
For each $n+1<=503$, a separate #code("extensions/cut144/Cut144.lean")[finite estimate] gives $a_n>0.15073313$. Thus $s_n<0$ and $D_n$ is nonsingular for $100000000/215073313<=alpha<1/2$. A #code("extensions/nine/Nine047.lean")[longer test] gives the same signs for $n+1<=2662$ and $u<=alpha<1/2$, where $u=50000/106383$. Neither finite range controls the infimum over all lengths.

#note[The uniform spectral-gap result of [3] applies on $[500/1031,1/2]$. Extending the interval of zero density does not by itself extend that gap estimate.]

#pagebreak()
= 4   An upper bound on possible returns
We need a separate upper bound where the cut signs have been checked only at finite sizes. At a fixed coupling set $epsilon=1/alpha-2$. For real matrices $A,B,U$ of a common order, with $U$ symmetric, define
$ Phi(X)&=A^top X A+B^top X B, quad chi(X)=A^top X B+B^top X A,\
  J&=chi(chi(I)),\
  C&=epsilon^2 I+4(1+epsilon) B^top B-4 B^top J B-2 epsilon J. $
#key[
  The #code("extensions/trial/TrialTransfer.lean")[trial-state bound] gives $e(alpha)<=alpha^2 delta/2$ whenever
  $ I-Phi(I)>=0, quad U<=0, quad C+Phi(U)-U<=delta I. $
]
To preserve the norm at each step, adjoin to the two branches $A x,B x$ a separate branch $R x$ with $R^top R=I-Phi(I)$. The extra branch contributes no off-diagonal flip. The term $(R x)^top U (R x)$ is nonpositive. The third inequality bounds the increase in the cut energy after adding the potential $U$. Iterating gives a bound of the form $c+n delta$ on unit inputs, and division by length removes $c$.

At $u=50000/106383$ the auxiliary dimension is 1,024. The #code("extensions/precision/PrecisionBound.lean")[exact calculation] checks 1,048,576 entries in four blocks of order 512 and gives $e(u)<195/10^24$.

#sub[Bounding the height after a zero]
Write $S(x)=sqrt(2e(x))$. The #code("Kitaev/Modulus.lean")[two-coupling inequality] gives
$ abs(b S(x)-x S(b))<= abs(b-x). $
Using $b=p$ and $x=0.460135$ proves the small strict margin in Theorem 1. Now suppose $p<=x<=1/2$ and $S(x)>=q=687/400000$. Since $e(p)=0$, we have $x>=L=0.460135(1+q)$.

At a trial point $b$ with $S(b)<=s<1$, if $b(1-q)<L(1-s)$ then $x<=b$ contradicts the inequality. Hence $x>b$ and $x>=b(1+q)/(1+s)$. Use this as the next $L$. The first fifteen trials from $0.46095$ to $0.47660$ and one final step at $b=500/1049$ with $s=0$ force $x$ into the interval of zeros. This contradicts $S(x)>=q$ and gives $e(x)<q^2/2$.

#block(width:100%,above:6pt,below:2pt)[
  #set text(size: 10.35pt)
  #align(center,table(columns:(1.16fr,1fr)*3,align:center+horizon,stroke:none,
    fill:(x,y)=> if y==0 {rgb("#dcefeb")} else if calc.even(y) {rgb("#f2f6f8")},
    inset:(x:4pt,y:2pt),
    ..(([$b$],[$10^7 s$])*3),
    [0.46095],[16008], [0.46400],[3014], [0.47060],[446],
    [0.46115],[14007], [0.46500],[2036], [0.47210],[334],
    [0.46150],[10732], [0.46615],[1407], [0.47360],[258],
    [0.46200],[9165], [0.46760],[909], [0.47510],[208],
    [0.46300],[2513], [0.46910],[617], [0.47660],[157],
  ))
]
#note[The refined #code("extensions/results/B28Return.lean")[height estimate] works after any zero in the stated range. It leaves open whether a positive value occurs there.]

#pagebreak()
= 5   Formal statements and verification
The #link(home+"/tree/v1.7.0")[versioned repository] contains the Lean sources, integer certificates and verification logs. The proof uses Lean and Mathlib 4.38.0-rc2. Each link below opens the relevant statement.

#divisions((1.1fr,1.55fr),
 [#lab[Conclusion]], [#lab[Lean declaration]],
 [Theorem 1], [#code(result)[`Theory.B28.bounds`]],
 [Positive density], [#code("extensions/rise/RiseTotal.lean")[`SpinRise.covered`]],
 [Zero interval], [#code("extensions/interval98/Interval98Bracket.lean")[`KitaevCut.Count.Interval98.zero`]],
 [Small value at $u$], [#code("extensions/precision/PrecisionBound.lean")[`KitaevCut.Trial.precise`]],
 [Height after a zero], [#code("extensions/results/B28Return.lean")[`KitaevCut.Trial.Envelope.tighter`]],
 [Finite cuts], [#code(result)[`B28.cuts503` and `B28.cuts2662`]],
 [Single-transition criterion], [#code("Kitaev/Cut/Transitions.lean")[`KitaevCut.single_iff_limits`]],
)
#small[Short names in this table omit the namespace #raw("Theory.").]

#sub[Reproduction]
From the repository root, the first command checks the hashes. The second rebuilds the proof and runs the axiom audits. The #code("verification/README.md")[verification guide] describes prerequisites, separate arithmetic checks and incremental builds.
#block(width:100%,inset:9pt,fill:rgb("#f0f4f6"))[
  #raw("sha256sum --check --quiet verification/sources.sha256")#linebreak()
  #raw("nice -n 19 bash extensions/results/check.sh")
]
The axiom audit permits only propositional extensionality, classical choice and the quotient axiom. Numerical searches supplied candidates. Lean checks the inequalities needed for the stated conclusions.

#sub[References]
#small[
  [1] U. Miura, K. Shimomura and K. Totsuka. Interacting Kitaev chain with $cal(N)=1$ supersymmetry. #link("https://doi.org/10.1103/PhysRevB.109.085141")[Physical Review B 109, 085141 (2024)].#parbreak()
  [2] U. Miura and K. Totsuka. Emergent spacetime supersymmetry in an interacting Kitaev chain with explicit supersymmetry. #link("https://doi.org/10.1103/PhysRevB.111.075136")[Physical Review B 111, 075136 (2025)].#parbreak()
  [3] B. Kuprel. #code("output/pdf/kitaev-bound.pdf")[Two-sided bounds on supersymmetry restoration in the interacting Kitaev chain]. Preprint, December 2026. See Proposition 4 and the certificate appendices.
]
#note[Authorship and AI use. Brett Kuprel directed the project. OpenAI Codex assisted with the extensions, proof search, computations, Lean formalization and writing. The earlier preprint records contributions by Codex and Anthropic Claude. This note has not been peer reviewed.]
