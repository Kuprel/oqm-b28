#set document(date: none, title: "A larger interval of zero energy density for the interacting Kitaev chain")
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
    #text(font: "Lato", size: 9pt, fill: gray)[Extension to the zero-density proof #h(1fr) #counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 11.5pt, fill: ink, lang: "en")
#set par(leading: 0.63em, spacing: 0.87em, justify: true)
#show heading: it => block(above: 17pt, below: 9pt, text(font: "Lato", size: 13pt, fill: sea, it.body))
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#let title(body) = block(above: 0pt, below: 13pt, text(font: "Lato", weight: "bold", size: 22pt, fill: ink, body))
#let boxeq(body) = block(width: 100%, fill: rgb("#eef6f5"), inset: (x: 12pt, y: 10pt),
  stroke: (left: 2pt + sea), above: 10pt, below: 11pt, body)

#title[A larger interval of zero energy density \ for the interacting Kitaev chain]
Let $e(alpha)$ denote the thermodynamic ground energy per site of the periodic supersymmetric Kitaev chain, and $p$ its first zero on $[0,1/2]$. The new upper bound is independent of any assumption about the number of phase transitions.
#boxeq[
  #tag[RESULT]
  $ 0.4601 + 2 dot 10^(-28) < p <= frac(125,258) < 0.4845,
    quad e(alpha)=0 quad "for" quad frac(125,258) <= alpha <= frac(1,2). $
]
The earlier upper bound was $500/1031 approx 0.484966$. The improvement covers every coupling down to $125/258 approx 0.484496$. The uniform spectral gap is still proved only on $[500/1031,1/2]$. Both B28 questions remain open. It is unknown whether $p<0.47$ and whether the zeros form an interval.

= 1  /  The estimate needed at the new endpoint
Use $epsilon = 1/alpha - 2$. In the notation of the preprint, let $T_n$ flip the first of $n$ bits, with $T_0=I$. The symmetric signed charge is given by
$ D_0(epsilon) = epsilon - 1, quad
  D_(n+1)(epsilon) = mat(D_(n)(epsilon), epsilon I; epsilon I, -D_(n)(epsilon) - 2 T_n). $
Theorem A of the preprint gives zero density for $0<epsilon<1$ if $D_(n)(epsilon)^2 >= kappa I$ for all $n$, with $kappa>epsilon^2/4$. Theorem B established $kappa=1/1000$ through $epsilon=31/500$. At $8/125$ the old bound falls just short of the threshold in Theorem A.

#block(above: 10pt, below: 12pt)[
#set text(size: 10.5pt)
#table(columns: (1fr, 1.4fr, 1fr, 1.1fr), align: (left, center, center, center),
  stroke: none, inset: (x: 4pt, y: 6pt), fill: (x,y) => if y == 0 {rgb("#eaf0f4")},
  [#sans[*Proof*]], [#sans[*Range of*] $epsilon$], [#sans[*Max.*] $epsilon^2/4$], [#sans[*Proved*] $kappa$],
  [Theorem B], [$(0,31/500]$], [0.000961], [$1/1000$],
  table.hline(stroke: 0.5pt+linecolor),
  [#text(fill: sea)[*Extension*]], [$[31/500,8/125]$], [0.001024], [$1827/409600$],
  table.hline(stroke: 0.5pt+linecolor))
]
= 2  /  From two endpoints to a continuum
The extension uses a new pair of certificates at $epsilon=8/125$. They give 368 energy inequalities and 119 inequalities for the cost of localization. With the 368 and 122 inequalities from $31/500$, there are 977 matrix tests in all. The word states and blocks of 847 sites are unchanged.

For $epsilon=(1-t)epsilon_1+t epsilon_2$ the bond at the interpolated point equals the weighted average of the endpoint bonds minus $t(1-t)(epsilon_1-epsilon_2)^2 I$. The remaining quadratic terms are convex with the favorable sign. For each required inequality the check bounds the loss $L t(1-t)$ by the available margin $(1-t) A+t B$ throughout $[0,1]$. Since $epsilon_2-epsilon_1=1/500$, all these tests are rational. For $A,B>=0$ the required inequality is equivalent to
$ L <= A + B quad "or" quad (L-A-B)^2 <= 4 A B. $
Indeed, for $0<t<1$, divide by $t(1-t)$ and minimize $A/t+B/(1-t)$. Its infimum is $(sqrt(A)+sqrt(B))^2$. This gives one set of constants valid throughout the added interval, so a single sequence of tables suffices.

#block(above: 14pt, stroke: (top: 0.5pt+linecolor), inset: (top: 8pt))[
  #set text(size: 9.8pt, fill: gray)
  #tag[REFERENCE] #h(3pt) B. Kuprel, _Two-sided bounds on supersymmetry restoration in the interacting Kitaev chain_, preprint, 24 December 2026. Theorems A and B and Appendices A and B give the notation, local inequalities and doubling argument used here.
]

#pagebreak()
#title[The all-length bound and its consequences]
= 3  /  From local inequalities to every chain length
For $n<=5$ the direct bound $1-12epsilon$ is at least $29/125$. The certificate for short chains covers $6<=n<=1000$. For larger chains use the neighboring block argument of Appendices A and B of the preprint. The first step multiplies a signed table value by the positive factor $G=1+gamma_0$. The two directed roundings use
$ 1262406807358 / 2^40 <= G <= 1262406807359 / 2^40 . $
A negative value uses the lower endpoint. This improves the earlier lower estimate $G>=1$ without changing the decision function.

Twelve doublings give thirteen tables and twelve intermediate tables with $200 times 200$ cells apiece. Each integer $x$ encodes $(x-65536)/131072$. For $phi(u)=max(u,0)^2$, the last table satisfies
$ V_(12)(l,r) >= frac(1240,131072) - 4 phi(3/10-l) - 4 phi(r-3/10). $
At level $j>=12$ choose the squared width $w_j^2=(3/4)^(j-12)/1040$. The first loss is at most $1/800$, and each subsequent loss is at most three quarters of the preceding bound. At sufficiently large scale the group left of the chain has $l=1$ and the group containing the chain has $r<=3/10$. Thus the two penalties vanish and
$ D_(n)(epsilon)^2 >= (frac(1240,131072)-frac(1,200)) I
    = frac(1827,409600) I. $
This proves the square bound used on page one. Substitution into Theorem A and union with the earlier interval prove zero density on $[125/258,1/2]$. The lower bound for $p$ uses the existing positive-density certificate and the two-coupling estimate.

= 4  /  A size-dependent restriction on determinant roots
For $x,y>0$, the block recursion and symmetry cancel the cross terms in the squared norm and give
$ norm((D_(n)(x) - D_(n)(y))v)^2 = (n+1)(x-y)^2 norm(v)^2 . $
At a positive determinant root $y$, take a nonzero vector in the kernel and set $x=8/125$. The two square bounds exclude all positive roots through $x$. Consequently
$ y >= frac(8,125) + sqrt(frac(1827,409600(n+1))). $
Thus one can exclude an additional interval of width $frac(0.0667865 dots, sqrt(n+1))$ in every finite determinant test. No root count is needed to bound a possible rise of the density. For $p<=alpha<=q=125/258$, the two-zero estimate gives
$ e(alpha)<= frac(1,2) ((q-p)/(q+p))^2 < frac(990423841,2969625847682) < 0.000333519 . $
The same strict upper bound holds from $q$ to $1/2$, where the density vanishes.

#boxeq[
  #tag[VERIFICATION]
  #v(4pt)
  #set text(size: 10pt)
  See #raw("extensions/interval/") in the B28 repository. #raw("Bracket.lean") states the combined theorem. #raw("verify.py") checks the finite inequalities with integers and fractions. #raw("check.py") builds the Lean proofs. All 172 extension modules passed kernel replay. The ten audited theorems use only the three standard Lean axioms.
]
