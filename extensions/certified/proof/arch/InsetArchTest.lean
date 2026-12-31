import InsetPadSigned

/-!
# Integer assembly of a long realization

Every output row is assembled from certified short blocks and compared
against the arrays used by the storage proof. The coefficients in
these combinations are integers. The denominator 100000 accounts for
the charge, while the cost denominator differs between the two sides.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Board Metal Ends.Line.Rim

structure Arch where
  a : Rotor
  z : Shell.Rect
  f : Low
  v : Motion
  c : Relay
  u : Storage
  b : Hub
  n : ℕ
  m : ℕ
  weight : ℕ

namespace Arch
variable (x : Arch)

def k := 88+x.m
def dim := layers x.a.left*x.n + x.k
def byA (d : Bool) := slab x.n (x.c.A d)
def start :=
  stack x.a.left x.n (slab 1 x.f.b) zero zero (slab 1 x.b.Ub) zero zero (slab 1 x.b.Vb)
def impulse (d : Bool) :=
  let X := colsPad 0 x.n (x.byA (!d))
  let Y := colsPad (1*x.n) x.n (slab x.n (x.b.AA (!d)))
  let Z := (colsPad (1*x.n) x.n (slab x.n x.b.Two)).add
    (colsPad (2*x.n) x.n (slab x.n (x.b.AA true)))
  if x.a.left then
    (((X.scale 212943).sub (Y.scale 200000)).paint x.a.s.odd).scale (if d then 1 else -1)
  else
    (((X.scale 12943).sub (if d then Z.scale 200000 else zero)).paint x.a.s.odd).scale (-1)
def push (d : Bool) :=
  (((colsPad (3*x.n) x.n (x.byA d)).add
    (colsPad 0 x.n (slab x.n (x.b.UA d)))).scale 100000).add (x.impulse d)
def mask :=
  if x.a.left then colsPad (1*x.n) x.n (x.byA false)
  else (colsPad (1*x.n) x.n (x.byA true)).add (colsPad (2*x.n) x.n (x.byA false))
def rear (d : Bool) :=
  (colsPad (layers x.a.left*x.n) x.k (slab x.k (x.c.B d))).add
    (colsPad 0 x.n (slab x.n (x.b.VA d)))
def shift (d : Bool) :=
  let L := colsPad 0 x.n (diag scale)
  stack x.a.left x.n
    ((colsPad 0 x.n (x.byA d)).scale 100000)
    ((if d then zero else L).scale 100000) ((if d then L else zero).scale 100000)
    (x.push d)
    ((if d then x.mask else zero).scale 100000) ((if d then zero else x.mask).scale 100000)
    ((x.rear d).scale 100000)

def ports :=
  Board.ports x.dim (x.start.scale 100000) (x.shift false) (x.shift true)

def place (i n j m : ℕ) (A : Board) := rowsPad i n (colsPad j m A)
def both (i n j m : ℕ) (A : Board) :=
  (place i n j m A).add (place j m i n (A.turn n))

def body :=
  ((both (3*x.n) x.n 0 x.n (slab x.n x.f.Y)).add
    (both 0 x.n (layers x.a.left*x.n) x.k (slab x.k x.v.T))).sub
    (both 0 x.n 0 x.n (slab x.n x.b.TV))
def bit (d t : Bool) :=
  both ((if d then 4 else 5)*x.n) x.n ((if t then 2 else 1)*x.n) x.n
    ((slab x.n x.f.Y).paint x.a.s.odd)
def patch :=
  if x.a.left then (x.bit false true).add (x.bit true false)
  else x.bit true true
def core := x.body.sub (x.patch.scale 2)
def dotAt (i : ℕ) := place i x.n i x.n (slab x.n x.b.E)
def delta := ((x.dotAt 0).sub (x.dotAt (1*x.n))).sub (x.dotAt (2*x.n))
def leftCharge :=
  (((x.core.scale 50000).add (x.delta.scale 400000)).sub
    ((place 0 x.n 0 x.n (slab x.n x.b.Z)).scale x.weight)).sub ((x.dotAt 0).scale x.a.tax)
def rightCharge :=
  ((place 0 x.n 0 x.n (slab x.n x.f.Y)).scale x.weight).add (x.core.scale 50000)
def charge := if x.a.left then x.leftCharge else x.rightCharge
def den := if x.a.left then 100000 else x.weight

variable (w : Storage)
def first := snap (width x.dim) (2^54) 100000 x.ports (w.root x.dim)
def second := snap x.dim (2^54) x.den x.charge (w.cost x.dim)
def secure :=
  decide (4*(x.ports.cap+100000*radius) ≤ radix) &&
  decide (4*(x.charge.cap+x.den*radius) ≤ radix) &&
  decide (29000 ≤ x.weight) && decide (x.weight ≤ 40000)

structure Checked : Prop where
  cap : x.secure = true
  roots : ∀ i < x.dim, x.first w i = true
  costs : ∀ i < x.dim, x.second w i = true

def Ready := x.b.Facts x.a x.z x.f x.v x.c x.u x.n x.m

end Arch
end Theory.KitaevCut.Inset.Machine.Iron
