import SlideShift

/-!
# The sum of a zero insertion and a neighboring double flip
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Slide
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix Walsh
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def copyAt (i : ℕ) (x : Vec n) := slot false i x + slot true i (shift i x)

@[simp] theorem keep_copy (i : ℕ) (x : Vec (n+1)) :
    kept (copyAt (i+1) x) = copyAt i (kept x) := by simp [copyAt]
@[simp] theorem add_copy (i : ℕ) (x : Vec (n+1)) :
    added (copyAt (i+1) x) = copyAt i (added x) := by simp [copyAt]

@[simp] theorem copy_head (x : Vec n) : copyAt 0 x = pair x (T n *ᵥ x) := by
  apply halves_eq <;> simp [copyAt]

theorem copy_last (x : Vec n) : copyAt n x = flat x := by
  induction n with
  | zero => simp
  | succ n ih => apply halves_eq <;> simp [ih]

theorem copy_add (i : ℕ) (x y : Vec n) :
    copyAt i (x+y) = copyAt i x + copyAt i y := by
  have eq : shift i (x+y) = shift i x + shift i y := rfl
  rw [copyAt,eq,slot_add,slot_add,copyAt,copyAt]
  abel

theorem copy_scale (i : ℕ) (c : ℝ) (x : Vec n) :
    copyAt i (c • x) = c • copyAt i x := by
  have eq : shift i (c • x) = c • shift i x := rfl
  rw [copyAt,eq,slot_scale,slot_scale,copyAt,smul_add]

theorem copy_neg (i : ℕ) (x : Vec n) : copyAt i (-x) = -copyAt i x := by
  simpa using copy_scale i (-1) x

theorem copy_flat (hi : i ≤ n) (x : Vec n) :
    copyAt i (flat x) = flat (copyAt i x) := by
  induction n generalizing i with
  | zero =>
    obtain rfl := Nat.le_zero.mp hi
    apply halves_eq <;> simp only [copy_head,keep_flat,add_flat,keep_pair,add_pair,T_flat]
  | succ n ih =>
    cases i with
    | zero => apply halves_eq <;> simp [T_flat]
    | succ i => apply halves_eq <;> simp [ih (Nat.le_of_succ_le_succ hi)]

theorem copy_twist (hi : i ≤ n) (x : Vec n) :
    copyAt i (twist x) = twist (copyAt i x) := by
  induction n generalizing i with
  | zero =>
    obtain rfl := Nat.le_zero.mp hi
    apply halves_eq <;> simp only [copy_head,keep_twist,add_twist,keep_pair,add_pair,T_twist]
  | succ n ih =>
    cases i with
    | zero => apply halves_eq <;> simp [T_twist]
    | succ i => apply halves_eq <;> simp [copy_neg,ih (Nat.le_of_succ_le_succ hi)]

end
end Theory.KitaevCut.Slide
