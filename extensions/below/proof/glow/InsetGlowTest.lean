import InsetArchCost

/-!
# Identifying the mixed transfer equations

Three applications per endpoint have the same form. Only the
coefficient matrices, the direction array and the two input
dimensions change.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Board KitaevCheck
open Guard (Rows)

def swapRows (m n : ℕ) (A : Rows) : Rows := fun i => A (i%n*m+i/n)
def encode (n : ℕ) (A : Board) : Rows :=
  fun i => (A.row i + (radius:ℤ)*rep n).toNat

def copyRow (n k : ℕ) (A : Board) (B : Rows) (i : ℕ) :=
  clipped n k B i && decide ((slab n B).row i = A.row i)

namespace Metal.Relay

variable (d : Relay) (p q r n : ℕ) (A B : Bool → Rows) (M X : Rows)

def copyA (t : Bool) (i : ℕ) := every (fun j =>
  decide ((slab p (d.A t)).cell i j = (slab p (A t)).cell j i)) p
def copyB (t : Bool) (i : ℕ) := decide (d.B t i = B t i)

def checkX (i : ℕ) := clipped n (2^232) X i
def drive := snap n (2^234) scale (advance q r n M X) (slab n d.F)
def diff := encode n (d.removed n)
def checkDiff := copyRow n (2^238) (d.removed n) (d.diff n)

structure Linked : Prop where
  low : ∀ i < p, d.copyA p A false i = true
  high : ∀ i < p, d.copyA p A true i = true
  left : ∀ i < r, d.copyB B false i = true
  right : ∀ i < r, d.copyB B true i = true
  root : ∀ i < q*r, checkX n X i = true
  drive : ∀ i < p*r, d.drive q r n M X i = true
  read : ∀ i < p*r, d.checkDiff n i = true

end Metal.Relay
end Theory.KitaevCut.Inset.Machine.Iron
