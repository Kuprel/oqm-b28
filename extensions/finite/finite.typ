#set document(date: none, title: "Finite estimates at 0.47")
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
    #text(font: "Lato", size: 9pt, fill: gray)[Finite estimates at 0.47 #h(1fr) #counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 11.2pt, fill: ink, lang: "en")
#set par(leading: 0.6em, spacing: 0.78em, justify: true)
#show heading: it => block(above: 17pt, below: 9pt, text(font: "Lato", size: 13pt, fill: sea, it.body))
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#let title(body) = block(above: 0pt, below: 13pt, text(font: "Lato", weight: "bold", size: 22pt, fill: ink, body))
#let boxeq(body) = block(width: 100%, fill: rgb("#eef6f5"), inset: (x: 12pt, y: 10pt),
  stroke: (left: 2pt + sea), above: 10pt, below: 11pt, body)

#title[What can be certified at 0.47?]
Set $epsilon=1/alpha-2$ and $N=n+1$. For the signed charge $D_n(epsilon)$ of the interacting Kitaev chain, write $a_n$ for the first positive root of its determinant. The number of sites is $N$ and the number of free bits is $n$. We obtain two finite results.
#boxeq[
  $ a_n > 12769/100000 > 6/47 quad &(N <= 512), \
    D_n(epsilon)^2 >= epsilon^3/16 I quad &(N <= 502, quad 3/25 <= epsilon <= 6383/50000). $
]
The second interval includes both $alpha=0.47$ and $alpha=50000/106383<0.47$. To deduce zero limiting density at the latter point by the cubic criterion, the estimate there is still needed for $N>=503$.

= 1  /  Three estimates with a hard right boundary
At three centers $a$ the matrix certificates give $D_n(a)^2 >= (h-d(N-7)) I$ for $N>=7$. Each row uses 584 rational matrix inequalities. The last two certificates are new.
#block(above: 8pt, below: 8pt)[
#set text(size: 10.5pt)
#table(columns: (1.2fr, 1fr, 2.3fr, 2.3fr), align: (left,center,center,center), stroke: none, inset: (x: 5pt, y: 5pt), fill: (x,y) => if y == 0 {rgb("#eaf0f4")},
  [#sans[*Certificate*]], [$a$], [$h$], [$d$],
  [W072], [$0.072$], [$247781 \/ 2^19$], [$1643843699 \/ 2^44$],
  table.hline(stroke: 0.5pt+linecolor),
  [W110], [$0.110$], [$270928337403 \/ 2^40$], [$4546022797 \/ 2^44$],
  table.hline(stroke: 0.5pt+linecolor),
  [W120], [$0.120$], [$1691037639047 \/ 2^43$], [$352542019 \/ 2^40$])
]
At a determinant root $t>0$, apply the bound to a kernel vector. The identity $(D_n(t)-D_n(a))^2=N(t-a)^2 I$ gives
$ h+7d <= N ((t-a)^2+d). $
The all-length result already gives $a_n>0.07106$. At $N=615$, W072 contradicts the displayed inequality on $[0.07106,0.098]$ and W110 does so on $[0.098,0.122]$. Checking both endpoints suffices by convexity. Since the first roots decrease with length, $a_n>0.122$ for every $N<=615$. At $N=512$ the W120 inequality excludes $[0.120,0.12769]$. The intervals overlap, proving the first result.

= 2  /  A square bound through 502 sites
Use W120 and write $A=D_n(0.120)$ and $B=D_n(epsilon)$. Expanding $(A-16B)^2>=0$ yields
$ B^2 >= A^2/16 - (A-B)^2/15
   >= (frac(h-d(N-7),16)-frac(N(epsilon-0.120)^2,15)) I. $
The expression decreases in $N$ and in $epsilon$ over the stated range. At $N=502$ and $epsilon=0.12766$ it exceeds $0.0001322$, while $epsilon^3/16<0.0001301$. For $N<=6$ the simpler bound $(1-epsilon)(1-N epsilon)$ suffices.

= 3  /  Why a larger size needs another estimate
For W120 the bound $h-d(N-7)$ becomes negative at $N=607$, even at its center. The two other rows also have $d>0$, so taking the best of these three bounds cannot establish a positive lower bound for every length. The finite argument alone leaves the first zero $p$ undetermined.

#block(width: 100%, above: 12pt, stroke: (top: 0.5pt+linecolor), inset: (top: 7pt))[
  #tag[VERIFICATION] #h(5pt) #text(size: 9.6pt)[See #raw("extensions/finite/Finite047.lean") and #raw("verify.py") in the B28 sources. The upper bound for the first zero of the limiting density remains $50000/103553$.]
]
