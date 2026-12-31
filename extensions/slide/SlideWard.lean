import SlideMark

/-!
# An anticommutator for two different sizes
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Slide
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix Walsh
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def cost (t : ℝ) (i : ℕ) (x : Vec n) : Vec (n+1) :=
  t • slot false i x - (2:ℝ) • slot true i (shift i x) + (2:ℝ) • copyAt i (mark i x)

@[simp] theorem cost_left (t : ℝ) (x : Vec n) :
    cost t 0 x = t • pair x 0 - (2:ℝ) • pair 0 (T n *ᵥ x) := by
  simp [cost,copyAt,slot_zero]

theorem cost_top (t : ℝ) (i : ℕ) (x : Vec (n+1)) :
    kept (cost t (i+1) x) = cost t i (kept x) := by simp [cost]

theorem cost_low (t : ℝ) (hi : i ≤ n) (x : Vec (n+1)) :
    added (cost t (i+1) x) = cost t i (added x) +
      (2:ℝ) • (T (n+1) *ᵥ oddSlot i (added x) + oddSlot i (T n *ᵥ added x)) := by
  simp only [cost,add_add,add_sub,add_scale,add_slot,add_shift,add_copy,add_mark]
  cases i with
  | zero => simp only [↓reduceIte,odd_left,mark_zero];simp [copyAt,slot_zero]
  | succ i =>
    cases n with
    | zero => omega
    | succ n => simp [odd_anti]

theorem ward_left (t : ℝ) (x : Vec n) :
    D t (n+1) *ᵥ oddSlot 0 x + oddSlot 0 (D t n *ᵥ x) = cost t 0 x := by
  rw [cost_left,odd_zero,odd_zero]
  apply halves_eq <;> simp;abel

theorem ward (t : ℝ) (hi : i ≤ n) (x : Vec n) :
    D t (n+1) *ᵥ oddSlot i x + oddSlot i (D t n *ᵥ x) = cost t i x := by
  induction n generalizing i with
  | zero => obtain rfl := Nat.le_zero.mp hi;exact ward_left t x
  | succ n ih =>
    cases i with
    | zero => exact ward_left t x
    | succ i =>
      have hl := Nat.le_of_succ_le_succ hi
      apply halves_eq
      · rw [cost_top,← ih hl]
        simp only [keep_add,keep_D,keep_odd,add_odd,odd_add,odd_scale]
        module
      · rw [cost_low t hl,← ih hl]
        simp only [add_add,add_D,keep_odd,add_odd,odd_sub,odd_scale,mulVec_neg]
        module

end
end Theory.KitaevCut.Slide
