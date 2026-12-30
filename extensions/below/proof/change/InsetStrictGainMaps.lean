import InsetStrictGainCore
import InsetStrictStoreCoeffs

/-!
# Coefficients in the two change-of-model inequalities

The mixed series uses the normalized starting row and subtracts a second
series with its original, unnormalized row. The order of the delayed bits
is h,k on the left and h on the right. In both models s,t,z come last.
-/
set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Guard KitaevCheck

structure Short where
  s : Dyadic.Data
  r : StrictRun.Trial

def oddEntry (s : Dyadic.Data) (i j : ℕ) : ℤ :=
  if s.odd i = s.odd j then 0 else Dyadic.digit (s.rows i) j

def Short.oddOut (v : Short) (m i : ℕ) : ℤ :=
  2^296 * total (fun j => oddEntry v.s i j * v.s.selected v.s.terminal j) m

structure Joint where
  w : StrictStorage.Source
  v : Short
  n : ℕ
  m : ℕ

namespace Joint
variable (J : Joint)
def d := J.n + J.m
def a (k : ℕ) : ℤ :=
  if k < J.n then StrictStorage.a J.w k else -(2^148 * J.v.s.selected J.v.s.initial (k-J.n))
def b (k : ℕ) : ℤ :=
  if k < J.n then StrictStorage.b J.w k else 2^148 * J.v.s.selected J.v.s.terminal (k-J.n)
def p (k : ℕ) : ℤ :=
  if k < J.n then StrictStorage.p J.w k else -StrictRun.coeff J.v.r.row (k-J.n)
def q (k : ℕ) : ℤ :=
  if k < J.n then StrictStorage.q J.w k else StrictRun.coeff J.v.r.col (k-J.n)
def u (k : ℕ) : ℤ :=
  if k < J.n then StrictStorage.u J.w k else J.v.oddOut J.m (k-J.n)
def mass : ℤ := total (fun k => J.a k * J.b k) J.d

def split (s : Dyadic.Data) (e : Bool) (i j : ℕ) : ℤ :=
  if (s.odd i ^^ s.odd j) = e then Dyadic.digit (s.rows i) j else 0

def T (e : Bool) (i j : ℕ) : ℤ :=
  if i < J.n then
    if j < J.n then split J.w.s e i j else 0
  else if j < J.n then 0 else split J.v.s e (i-J.n) (j-J.n)

end Joint

structure Rate where
  num : ℤ
  den : ℤ
  cap : ℤ

namespace Rate
variable (r : Rate)
def price : ℤ := (2^112*r.cap)/1000000
def minusPrice : ℤ := (-2^112*r.cap*r.den)/(1000000*r.num)
def lag : ℤ := (-2^112*r.den)/r.num
def move (x : ℤ) := (2^28*r.num*x)/r.den
def pair (x : ℤ) := (-2*r.num*x)/(r.den*2^352)
def delay (x : ℤ) := (-2*r.num^2*x)/(r.den^2*2^120)
def delayed (x : ℤ) := (-2*r.num^2*x)/(r.den^2*2^352)
def first (x : ℤ) := (r.num*x)/(100000*r.den*2^120)
def last (x : ℤ) := x/(100000*2^120)
end Rate

structure Config where
  J : Joint
  r : Rate
  left : Bool
  flag : Bool

namespace Config
variable (c : Config)
def d := c.J.d
def n := if c.left then c.d+3 else c.d+2

def inCell (j : ℕ) : ℤ :=
  if j = c.n-1 then c.r.price else if j = c.n then c.r.minusPrice else 0

def outCell (j : ℕ) : ℤ :=
  if j < c.d then (if c.left then c.J.a j else c.J.b j) / 2^120
  else if c.left && j == c.d then c.r.pair c.J.mass else 0

def edge (e : Bool) (k j : ℕ) : ℤ :=
  c.r.move (if c.left then c.J.T e k j else c.J.T e j k)

def compA (k j : ℕ) : ℤ :=
  if k < c.d then
    if j < c.d then c.edge false k j else
    if !c.left && j == c.d then c.r.delay (c.J.a k) else 0
  else if k = c.n-1 then
    if j = c.n then 2^112 else 0
  else if c.left && k == c.d+1 then
    if j = c.n-1 then 2^112 else if j = c.n then c.r.lag else 0
  else 0

def forced (k : ℕ) : ℤ := if c.flag then 200000*c.J.a k else 0

def compB (k j : ℕ) : ℤ :=
  if k < c.d then
    if j < c.d then c.edge true k j else
    if j = c.n-1 then
      c.r.first (if c.left then 12766*(c.J.b k-c.J.q k)
        else 12766*(c.J.p k-c.J.a k)-c.forced k)
    else if j = c.n then
      Rate.last (if c.left then 12766*c.J.q k else -12766*c.J.p k+c.forced k)
    else if c.left && j == c.d then c.r.delayed (c.J.u k)
    else if c.left && j == c.d+1 then c.r.delay (c.J.b k)
    else 0
  else if k = c.d then
    if j = c.n-1 then 2^112 else if j = c.n then c.r.lag else 0
  else if k == c.n-1 && j == c.n+1 then 2^112
  else 0

def testMaps (D : Data) (k : ℕ) :=
  every (fun j => decide (cell (D.A k) j = c.compA k j) &&
    decide (cell (D.B k) j = c.compB k j)) (c.n+2)

def testVectors (D : Data) :=
  every (fun j => decide (cell D.U j = c.inCell j) &&
    decide (cell D.out j = c.outCell j)) (c.n+2)

end Config

end Theory.KitaevCut.Inset.Machine.StrictGain
