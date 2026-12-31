import InsetMistProducts

/-!
# Leading part of each linear cost

The small products are stored in row bundles. Position offsets count
rows of the larger system, and multiplication by m converts these to
offsets in the bundle.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Board Ends.Line.Rim
open Guard (Rows)

def insertRows (d k m : ℕ) := rowsPad (d*m) (k*m)

structure Spur where
  Y : Rows
  TV : Rows
  Z : Rows
  E : Rows
  edge : Bool → Rows
  step : Bool → Rows
  F : Rows
  B : Rows

namespace Spur
variable (a : Spur) (x : Arch) (m n : ℕ) (d : Relay) (X : Rows) (z : Bool → Rows)

def start (A : Rows) := insertRows 0 x.n m (slab n A)
def facing :=
  ((insertRows (3*x.n) x.n m (slab n a.Y)).add
    (insertRows (layers x.a.left*x.n) x.k m (slab n d.F))).sub (start x m n a.TV)
def atBit (t k : Bool) :=
  insertRows ((if t then 4 else 5)*x.n) x.n m
    ((slab n (a.edge k)).paint (fun i => x.a.s.odd (i/m)))
def strip :=
  (a.facing x m n d).sub ((if x.a.left then
    (a.atBit x m n false true).add (a.atBit x m n true false)
    else a.atBit x m n true true).scale 2)
def vac :=
  ((start x m n a.E).sub (insertRows (1*x.n) x.n m (slab n (a.step false)))).sub
    (insertRows (2*x.n) x.n m (slab n (a.step true)))
def first :=
  ((((a.strip x m n d).add ((a.vac x m n).scale 4)).scale 100000).sub
    ((start x m n a.Z).scale x.weight)).sub ((start x m n a.E).scale x.a.tax)
def last := ((start x m n a.Y).scale x.weight).add ((a.strip x m n d).scale 100000)
def raw := if x.a.left then a.first x m n d else a.last x m n d
def produce (i : ℕ) := clipped n (2^238) a.F i &&
  snap n (2^58) 100000 (a.raw x m n d) (slab n a.F) i
def initial := copyRow x.dim (2^231) (x.start.turn x.dim) a.B

structure Checked : Prop where
  small : ∀ i < x.n*m, clipped n (2^228) X i = true
  one : ∀ i < x.n*m, liftRows x.n m n x.f.Y X a.Y i = true
  coeff : ∀ i < x.n*m, liftRows x.n m n x.b.TV X a.TV i = true
  extra : ∀ i < x.n*m, liftRows x.n m n x.b.Z X a.Z i = true
  vac : ∀ i < x.n*m, liftRows x.n m n x.b.E X a.E i = true
  left : ∀ i < x.n*m, liftRows x.n m n x.f.Y (z false) (a.edge false) i = true
  right : ∀ i < x.n*m, liftRows x.n m n x.f.Y (z true) (a.edge true) i = true
  head : ∀ i < x.n*m, liftRows x.n m n x.b.E (z false) (a.step false) i = true
  tail : ∀ i < x.n*m, liftRows x.n m n x.b.E (z true) (a.step true) i = true
  start : ∀ i < 1, a.initial x i = true
  safe : 4*((a.raw x m n d).cap + 100000*radius) ≤ radix
  rows : ∀ i < x.dim*m, a.produce x m n d i = true

end Spur
end Theory.KitaevCut.Inset.Machine.Iron
