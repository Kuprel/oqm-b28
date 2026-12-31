import HarnackLayer

/-!
# Every adjacent flip occurs at rate at least twice the coupling
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {A B E F G : Mat n} {u v f : Cube n → ℝ}

theorem generator_pos (ht : 0 < t) (s : ℝ) (x y : Cube n) (h : x ≠ y) :
    0 ≤ generator t s n x y := by
  rw [generator,Matrix.sub_apply,Matrix.smul_apply,one_apply_ne h,smul_eq_mul,mul_zero,
    zero_sub,neg_nonneg]
  exact (site_edge ht n).neg x y h

theorem corner_pos (t : ℝ) (x y : Cube (n+1)) (h : x ≠ y) :
    0 ≤ corner (piece t n) x y := by
  rcases x with x|x <;> rcases y with y|y
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · have he : x ≠ y := fun p => h (by rw [p])
    change 0 ≤ piece t n x y
    rw [piece,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,one_apply_ne he,
      smul_eq_mul,smul_eq_mul,mul_zero,sub_zero]
    exact mul_nonneg (by norm_num) (next_nonneg n x y)

theorem minor_dup (h : Minor A F t) : Minor (dup A) (dup F) t := by
  rintro (x|x) (y|y) hxy
  · exact h _ _ fun e => hxy (by rw [e])
  · change t*0 ≤ (0:ℝ);rw [mul_zero]
  · change t*0 ≤ (0:ℝ);rw [mul_zero]
  · exact h _ _ fun e => hxy (by rw [e])

theorem dup_pos (ht : 0 < t) (s : ℝ) (x y : Cube (n+1)) (h : x ≠ y) :
    0 ≤ dup (generator t s n) x y := by
  rcases x with x|x <;> rcases y with y|y
  · exact generator_pos ht s _ _ (fun e => h (by rw [e]))
  · exact le_rfl
  · exact le_rfl
  · exact generator_pos ht s _ _ (fun e => h (by rw [e]))

theorem edge_minor (ht : 0 < t) (s : ℝ) (n i : ℕ) : Minor (generator t s n) (edge n i) (2*t) := by
  induction n generalizing s i with
  | zero =>
    intro x y h
    exact absurd (Subsingleton.elim (α := Unit) x y) h
  | succ n ih =>
    intro x y h
    rw [split ht,Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    apply le_add_of_le_of_nonneg _ (corner_pos t _ _ h)
    cases i with
    | zero => exact le_add_of_nonneg_left (dup_pos ht _ _ _ h)
    | succ i =>
      rw [edge_step]
      exact le_add_of_le_of_nonneg (minor_dup (ih _ i) _ _ h)
        (mul_nonneg (by positivity) (edge_nonneg _ _ _ _))

end
end Theory.KitaevCut.Harnack
