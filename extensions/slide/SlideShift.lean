import SlideInsert

/-!
# Bit flips on both sides of the inserted site
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Slide
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix Walsh
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def shift (i : ℕ) (x : Vec n) := x ∘ FarSign.flip n i

@[simp] theorem shift_head (x : Vec n) : shift 0 x = T n *ᵥ x := by
  cases n with
  | zero => rw [zero_T];rfl
  | succ n => apply halves_eq <;> simp only [keep_T,add_T] <;> rfl

@[simp] theorem keep_shift (i : ℕ) (x : Vec (n+1)) :
    kept (shift (i+1) x) = shift i (kept x) := rfl
@[simp] theorem add_shift (i : ℕ) (x : Vec (n+1)) :
    added (shift (i+1) x) = shift i (added x) := rfl

theorem shift_end (x : Vec n) : shift n x = x := by
  induction n with
  | zero => simp
  | succ n ih => apply halves_eq <;> simp [ih]

theorem shift_insert (hi : i ≤ n) (x : Vec n) :
    shift i (slot false i x) = slot true i x := by
  induction n generalizing i with
  | zero => obtain rfl := Nat.le_zero.mp hi;apply halves_eq <;> simp
  | succ n ih =>
    cases i with
    | zero => apply halves_eq <;> simp
    | succ i => apply halves_eq <;> simp [ih (Nat.le_of_succ_le_succ hi)]

theorem slot_after (b : Bool) (hi : i ≤ n) (hj : i ≤ j) (x : Vec n) :
    slot b i (shift j x) = shift (j+1) (slot b i x) := by
  induction n generalizing i j with
  | zero => obtain rfl := Nat.le_zero.mp hi;cases b <;> apply halves_eq <;> rfl
  | succ n ih =>
    cases i with
    | zero => cases b <;> apply halves_eq <;> rfl
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        apply halves_eq <;>
          simp only [keep_shift,add_shift,keep_slot,add_slot,
            ih (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj)]

theorem slot_before (b : Bool) (hi : i ≤ n) (hj : j < i) (x : Vec n) :
    slot b i (shift j x) = shift j (slot b i x) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => apply halves_eq <;> simp
      | succ j =>
        apply halves_eq <;>
          simp only [keep_shift,add_shift,keep_slot,add_slot,
            ih (Nat.le_of_succ_le_succ hi) (Nat.lt_of_succ_lt_succ hj)]

theorem slot_shift (b : Bool) (hi : i ≤ n) (j : ℕ) (x : Vec n) :
    ∃ k, slot b i (shift j x) = shift k (slot b i x) := by
  rcases lt_or_ge j i with hj|hj
  · exact ⟨j, slot_before b hi hj x⟩
  · exact ⟨j+1, slot_after b hi hj x⟩

end
end Theory.KitaevCut.Slide
