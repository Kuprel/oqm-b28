import InsetMetalFast
import InsetGuardJoin

/-!
# A bounded solution of the two-sided stationarity equation

Each column of W is a freely chosen comparison vector. The three heavy
checks here are W Qᵀ, D (W Qᵀ) and the resulting scalar losses on all
pairs of columns. The auxiliary rows H will be checked separately on
the permitted parity.
-/
set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal
open Board
open Guard (Rows)
structure Block where
  W : Rows
  U : Rows
  E : Rows
  H : Rows
  G : Rows
  D : Rows
  Q : Rows

namespace Block
variable (b : Block) (h q n : ℕ)

def coeff (i : ℕ) :=
  checkRaw n radius b.W i && checkRaw n radius b.U i && checkRaw n radius b.E i &&
  checkRaw n radius b.H i && (slab n b.W).check n (2^244) i &&
  ((slab n b.E).sub (slab n b.H)).check n (2^100) i

def first := agree n (spin q q n b.Q b.W) (slab n b.U)
def second := agree n (advance h q n b.D b.U) (slab n b.E)
def gram (i : ℕ) := checkRaw n radius b.G i && agree n (loss (h*q) n n b.W b.E) (slab n b.G) i

structure Checked : Prop where
  coeff : ∀ i < h*q, b.coeff n i = true
  first : ∀ i < h*q, b.first q n i = true
  second : ∀ i < h*q, b.second h q n i = true
  gram : ∀ i < n, b.gram h q n i = true
  cost : ∀ i < h, (checkRaw h radius b.D i && (slab h b.D).check h (2^248) i) = true
  dual : ∀ i < q, checkRaw q radius b.Q i = true

end Block
end Theory.KitaevCut.Inset.Machine.Iron.Metal
