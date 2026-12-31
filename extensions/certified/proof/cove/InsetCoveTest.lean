import InsetBudCost
import InsetMistCentral

/-!
# A square certificate on the space of central directions

The two dual estimates do not need to be symmetric before addition.
The square represents the symmetric part minus 2⁻³⁰ times the identity.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Board Metal
open Guard (Rows)

structure Cove where
  A : Rows
  C : Rows

namespace Cove
variable (v : Cove) (n : ℕ) (M : Board) (P Q G H : Rows)

def contribution (P G : Rows) := ((slab n P).scale 2).sub (slab n G)
def table := (M.add (contribution n P G)).add (contribution n Q H)
def part := ((slab n v.A).add ((slab n v.A).turn n)).sub (diag (2^195))
def read (i : ℕ) := clipped n (2^238) v.C i &&
  copyRow n (2^246) (table n M P Q G H) v.A i
def square := snap n (2^258) (2^223) (loss n n n v.C v.C) (v.part n)

structure Checked : Prop where
  cap : (table n M P Q G H).cap + radius < radix
  read : ∀ i < n, v.read n M P Q G H i = true
  square : ∀ i < n, v.square n i = true
end Cove
end Theory.KitaevCut.Inset.Machine.Iron
