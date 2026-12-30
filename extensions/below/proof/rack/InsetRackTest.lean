import InsetBudRoot

/-!
# Short certificates for the child terms and live columns

The two halves of the child cost on the left are checked once. On
the right only the low restriction contributes to the offset.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Board Metal Ends.Line.Rim KitaevCheck
open Guard (Rows)

def checkTurn (m : ℕ) (A B : Rows) := copyRow m (2^230) ((slab m A).turn m) B

structure Rack where
  A : Rows
  B : Bool → Rows
  G : Rows
  X : Bool → Rows
  Y : Bool → Rows

namespace Rack
variable (a : Rack) (x y : Arch) (n : ℕ) (G : Rows) (k : Bool)

def signedRow := copyRow n (2^238) ((slab n G).paint (fun i => x.a.s.odd (i/y.n))) a.G
def rotate := spinRows y.n y.n n (a.B (!k)) a.G (a.X k)
def next := liftRows x.n y.n n a.A (a.X k) (a.Y k)
def entry :=
  (insertRows 0 x.n y.n (slab n (a.X k))).sub (insertRows (1*x.n) x.n y.n (slab n (a.Y k)))
def rail := fork y.n (a.entry x y n false) (a.entry x y n true)
structure Checked : Prop where
  low : ∀ i < x.n, checkTurn x.n (x.c.A false) a.A i = true
  first : ∀ i < y.n, checkTurn y.n (y.c.A false) (a.B false) i = true
  last : ∀ i < y.n, checkTurn y.n (y.c.A true) (a.B true) i = true
  mark : ∀ i < x.n*y.n, a.signedRow x y n G i = true
  left : ∀ i < x.n*y.n, a.rotate y n false i = true
  right : ∀ i < x.n*y.n, a.rotate y n true i = true
  head : ∀ i < x.n*y.n, a.next x y n false i = true
  tail : ∀ i < x.n*y.n, a.next x y n true i = true

end Rack

namespace Links
variable (w : Lamp) (x y : Arch) (n : ℕ) (X : Rows) (z : Bool → Rows) (A : Board)

def matchBit (W i : ℕ) (t : Bool) := ((W >>> i)%2 == if t then 1 else 0)
def mask := every (fun k => every (fun i =>
    matchBit w.high (k*x.n+i) (layerOdd x.a.left k ^^ x.a.s.odd i)) x.n) (layers x.a.left) &&
  every (fun i => matchBit w.high (layers x.a.left*x.n+i) (x.a.left ^^ x.a.grade i)) x.k &&
  matchBit w.low 0 false &&
  every (fun i => matchBit w.low (1+(0*y.n+i)) (y.a.s.odd i) &&
    matchBit w.low (1+(1*y.n+i)) (!y.a.s.odd i)) y.n
def select (i : ℕ) :=
  if i%width y.n = 0 then X (i/width y.n*y.n+y.a.s.vacuum)
  else z (decide (y.n < i%width y.n)) (Metal.part y.n i)
def image (i : ℕ) := decide (w.c i = select y X z i)
def charge := A.sub (insertRows 0 x.n (width y.n) (slab n w.mu))
def offset := snap n (2^60) 1 (charge w x y n A) (w.offset x.n y.n n)

structure Checked : Prop where
  signs : mask w x y = true
  image : ∀ i < x.n*width y.n, image w y X z i = true
  cap : 4*((charge w x y n A).cap + 1*radius) ≤ radix
  rail : ∀ i < x.dim*width y.n, offset w x y n A i = true

end Links
end Theory.KitaevCut.Inset.Machine.Iron
