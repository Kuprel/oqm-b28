import ShadePairing

/-!
# Counting a distinguished mark in all positions
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Shade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem position {x : Vec n} (hx : Cone x) (k i : ℕ) :
    2 * ((i:ℝ)+1) * (x ⬝ᵥ part n k (i+1)) ≤
      3 * ((k:ℝ)-i) * (x ⬝ᵥ part n k i) := by
  induction k generalizing x i with
  | zero =>
    rw [part_high (Nat.succ_pos i),dotProduct_zero]
    cases i with
    | zero => simp
    | succ i => rw [part_high (Nat.succ_pos i),dotProduct_zero];simp
  | succ k ih =>
    have he := step_bound hx (part_cone n k i)
    have ha := ih hx.stay i
    rw [← symm_dot (symm_idle n),← symm_dot (symm_idle n)] at ha
    rw [part_next,dotProduct_add,Nat.cast_succ]
    cases i with
    | zero =>
      rw [part_null]
      simp only [Nat.cast_zero] at ha ⊢
      linarith only [ha,he]
    | succ i =>
      have hb := ih hx.mark i
      rw [← symm_dot (symm_paint n),← symm_dot (symm_paint n)] at hb
      rw [part_next,dotProduct_add]
      simp only [Nat.cast_succ] at ha ⊢
      linarith only [ha,hb,he]

theorem successive (n k i : ℕ) :
    2 * (i+1) * (straight n k).coeff (i+1) + 3 * i * (straight n k).coeff i ≤
      6 * k * (straight n k).coeff i := by
  have he := position (free_cone n) (2*k) i
  rw [← straight_coeff,← straight_coeff] at he
  push_cast at he
  have g : 2 * ((i:ℝ)+1) * (straight n k).coeff (i+1) +
      3 * i * ((straight n k).coeff i:ℝ) ≤ 6 * k * ((straight n k).coeff i:ℝ) := by
    linarith only [he]
  exact_mod_cast g

theorem high (h : 6*k ≤ 5*i + 2) :
    (crossed n k).coeff (i+1) ≤ (straight n k).coeff i := by
  apply (le_straight n k (i+1)).trans
  have he := (successive n k i).trans (Nat.mul_le_mul_right _ h)
  rw [show 5*i+2 = 2*(i+1)+3*i by omega,add_mul] at he
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right he) (by omega)

end
end Theory.KitaevCut.Shade
