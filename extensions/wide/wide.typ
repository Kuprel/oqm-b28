#set document(date: none, title: "The charge square through 755 sites")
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
    #text(font: "Lato", size: 9pt, fill: gray)[The charge square through 755 sites #h(1fr) #counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 11.7pt, fill: ink, lang: "en")
#set par(leading: 0.6em, spacing: 0.78em, justify: true)
#show heading: it => block(above: 17pt, below: 9pt, text(font: "Lato", size: 13pt, fill: sea, it.body))
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#let title(body) = block(above: 0pt, below: 13pt, text(font: "Lato", weight: "bold", size: 22pt, fill: ink, body))
#let boxeq(body) = block(width: 100%, fill: rgb("#eef6f5"), inset: (x: 12pt, y: 10pt),
  stroke: (left: 2pt + sea), above: 10pt, below: 11pt, body)

#title[The charge square through 755 sites]
Let $D_n(b)$ be the signed charge on $n$ free bits, $N=n+1$ the number of sites, and $a_n$ the first positive root of $det D_n(t)$. Write $b = 1/alpha - 2$. We prove
#boxeq[
  $ D_n(b)^2 &>= b^3/16 I quad (N <= 755, quad 0.050 <= b <= 0.12767), \
  a_n &> 0.12767 quad (N <= 772). $
]
Both conclusions apply at $b=6/47$ and at $b_0=6383/50000$. The latter corresponds to $alpha_0=50000/106383<0.47$. The cubic criterion gives zero limiting energy density at $alpha_0$ if the first inequality at $b_0$ also holds for every $N >= 756$.

= 1  /  Four estimates at fixed parameters
Each certificate gives $D_n(a)^2 >= (h-d(N-7)) I$ for $N>=7$. The last column is the interval of $b$ on which we will use that estimate.
#block(above: 9pt, below: 9pt)[
#set text(size: 10.8pt)
#table(columns: (1.4fr, .9fr, 2.1fr, 1.7fr, 2.1fr), align: (left,center,center,center,center), stroke: none, inset: (x: 4pt, y: 5pt), fill: (x,y) => if y == 0 {rgb("#eaf0f4")},
  [#sans[*Input*]], [$a$], [$2^44 h$], [$2^44 d$], [$[l,r]$],
  [W072], [$0.072$], [8314150715392], [1643843699], [$[0.050,0.094]$],
  table.hline(stroke: 0.5pt+linecolor),
  [W100K64], [$0.100$], [5174347809728], [2677142199], [$[0.094,0.112]$],
  table.hline(stroke: 0.5pt+linecolor),
  [W110], [$0.110$], [4334853398448], [4546022797], [$[0.112,0.117]$],
  table.hline(stroke: 0.5pt+linecolor),
  [H122A], [$0.122$], [2927259195817], [3254761250], [$[0.117,0.12767]$])
]
H122A uses an eight-bit window. Three matrix inequalities and four more at each of 140 levels yield the last row for $N>=8$. The seven-site estimate follows from the earlier W120 bound at $0.120$ by expanding $(D_6(0.120)-(11/10)D_6(0.122))^2 >= 0$.

= 2  /  The square estimate
Put $A=D_n(a)$ and $B=D_n(b)$. Since $(A-B)^2=N(a-b)^2 I$ and $(A-16 B)^2>=0$,
$ B^2 >= A^2/16 - (A-B)^2/15 >= (frac(h-d(N-7),16)-frac(N(b-a)^2,15)) I. $
For each row the scalar bound at $N=755$ exceeds $r^3/16$ at both $b=l$ and $b=r$. Its concavity in $b$ and decrease in $N$ prove the claim for $7<=N<=755$. For $N<=6$, the elementary bound $(1-b)(1-N b)$ suffices.

At $b_0$ the last row gives a lower bound above $0.0001379$ at 755 sites, against $b_0^3/16 < 0.0001301$. At 756 sites this same expression is below $0.0001300$. Hence this choice of estimate reaches its limit even though the underlying matrix may have a larger lower bound.

= 3  /  Which roots are excluded?
A unit vector in the kernel at $t>0$ gives $h+7d<=N((t-a)^2+d)$. At $N=772$ the four rows contradict this inequality on their respective intervals. The earlier all-length result excludes $0<t<=0.07106$, and the first roots decrease with size. Hence $a_n>0.12767$ through 772 sites. Each $d$ is positive, so these estimates alone cannot give the required bound in the limit.

#block(width: 100%, above: 11pt, stroke: (top: 0.5pt+linecolor), inset: (top: 7pt))[
  #tag[VERIFICATION] #h(5pt) #text(size: 9.6pt)[See #raw("extensions/wide/Wide047.lean") and #raw("verify.py"). The independent arithmetic checks use integers and rational numbers. Lean kernel replay covers 39 modules in this extension.]
]
