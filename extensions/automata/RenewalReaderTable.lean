import RenewalReaderComplete

/-!
# A rectangular table of aligned states

The coefficients below need not give a basis. After any letter, the
two entries of a pair must expand with the same coefficients. The
only sums are over rows of a supplied finite table.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

variable {I : Type} [Fintype I] {f g : Series}

structure Table (a : Rep f) (b : Rep g) (I : Type) [Fintype I] where
  l : I → a.A.E
  r : I → b.A.E
  start : I → ℝ
  T : Bool → Matrix I I ℝ
  left : ∑ i, start i • l i = a.z
  right : ∑ i, start i • r i = b.z
  first (c : Bool) (i : I) : a.A.step c (l i) = ∑ j, T c i j • l j
  second (c : Bool) (i : I) : b.A.step c (r i) = ∑ j, T c i j • r j
  same (i : I) : a.A.obs (l i) = b.A.obs (r i)

namespace Table

variable {a : Rep f} {b : Rep g} (t : Table a b I)

theorem read_row (w : Word) (i : I) : a.A.read (t.l i) w = b.A.read (t.r i) w := by
  induction w generalizing i with
  | nil => exact t.same i
  | cons c w ih =>
    change a.A.read (a.A.step c (t.l i)) w = b.A.read (b.A.step c (t.r i)) w
    simp only [t.first,t.second,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,ih]

include t in
theorem sound : f = g := by
  rw [← a.spec,← b.spec,← t.left,← t.right,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,funext fun w => t.read_row w i]

include t in
theorem witness : Nonempty (Witness a b) := (has_witness a b).mpr t.sound

end Table

end
end Theory.KitaevCut.Renewal.Ends.Automata
