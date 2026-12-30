import InsetArrayMatch

/-!
# Finite residual checks for transfer equations

We check a candidate solution X to X − A₀ X B₀ᵀ − A₁ X B₁ᵀ = F for
all right hand sides simultaneously. The first two products are
rounded with a verified error before multiplication on the right.
-/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal
open Board
open Guard (Rows)

def clipped (m k : ℕ) (X : Rows) (i : ℕ) :=
  checkRaw m radius X i && (slab m X).check m k i

structure Relay where
  A : Bool → Rows
  B : Bool → Rows
  X : Rows
  F : Rows
  Y : Bool → Rows

namespace Relay
variable (c : Relay) (p q n : ℕ)

def rowsA (i : ℕ) :=
  clipped p (2^226) (c.A false) i && clipped p (2^226) (c.A true) i
def rowsB (i : ℕ) :=
  clipped q (2^226) (c.B false) i && clipped q (2^226) (c.B true) i
def inputs (i : ℕ) :=
  clipped n (2^236) c.X i && checkRaw n radius c.F i &&
  clipped n (2^236) (c.Y false) i && clipped n (2^236) (c.Y true) i
def multiply (d : Bool) :=
  snap n (2^234) scale (advance p q n (c.A d) c.X) (slab n (c.Y d))
def sum := (spin q q n (c.B false) (c.Y false)).add (spin q q n (c.B true) (c.Y true))
def residual :=
  snap n (2^240) scale (c.sum q n) ((slab n c.X).sub (slab n c.F))

structure Checked : Prop where
  left : ∀ i < p, c.rowsA p i = true
  right : ∀ i < q, c.rowsB q i = true
  inputs : ∀ i < p*q, c.inputs n i = true
  zero : ∀ i < p*q, c.multiply p q n false i = true
  one : ∀ i < p*q, c.multiply p q n true i = true
  residual : ∀ i < p*q, c.residual q n i = true

end Relay
end Theory.KitaevCut.Inset.Machine.Iron.Metal
