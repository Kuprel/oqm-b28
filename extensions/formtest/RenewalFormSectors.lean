import RenewalFormCoordinates

/-!
# Dropping the forbidden parity entries in both finite comparisons
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

def middleWord : Option Bool → Word
  | none => []
  | some i => [i]

namespace Coordinates
variable {I J : Type} {u : Series} {n : ℕ} {s : ℝ}

def restrict (C : Coordinates I J) (e : ℝ) (k : Column) (t : I × J) : ℝ :=
  if C.σ t.1 * C.τ t.2 = e then C.entry k t else 0

def sections (C : Coordinates I J) (s : ℝ) (k : SlotColumn) (t : Key I J) : ℝ :=
  if t.1 = k.1 then C.restrict (s * sign (middleWord k.1)) k.2 t.2 else 0

def dataAt (C : Coordinates I J) (u : Series) (t : Key I J) :=
  C.data u (middleWord t.1) t.2

variable [Fintype I] [Fintype J]

theorem restricted_frame (hu : Stops n u) (hs : Pure s u)
    {C : Coordinates I J} {k : Column} (hk : C.Encoded k) (w : Word) :
    readOpen u w k = C.restrict (s * sign w) k ⬝ᵥ C.data u w := by
  rw [read_frame hu hk w,dotProduct,dotProduct]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : C.data u w t = 0
  · simp [ht]
  · simp [restrict,C.sector_data hu hs w t ht]

theorem nearby_is (u : Series) (k : SlotColumn) :
    readSlot u k = readOpen u (middleWord k.1) k.2 := by
  rcases k with ⟨_|i,p,q⟩ <;> rfl

theorem section_frame (hu : Stops n u) (hs : Pure s u)
    {C : Coordinates I J} {k : SlotColumn} (hk : C.Encoded k.2) :
    readSlot u k = C.sections s k ⬝ᵥ C.dataAt u := by
  rw [nearby_is,restricted_frame hu hs hk,dotProduct,dotProduct,
    Fintype.sum_prod_type (α₁ := Option Bool)]
  rw [Finset.sum_eq_single k.1]
  · exact Finset.sum_congr rfl (fun _ _ => by simp [sections,dataAt])
  · intro j _ hj
    simp [sections,hj]
  · simp

end Coordinates

theorem sign_cases (w : Word) : sign w = 1 ∨ sign w = -1 := by
  induction w with
  | nil => exact Or.inl rfl
  | cons c w ih =>
    cases c
    · exact ih
    · rcases ih with h|h <;> simp [sign,h]

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
