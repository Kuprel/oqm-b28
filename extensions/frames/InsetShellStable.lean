import InsetShellSide

/-!
# Exponential stability at radius 1001/1000
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Machine.Shell
open Guard Ends Matrix Finset KitaevCheck
noncomputable section
variable {n : ℕ} {s : Side}

theorem Pass.bound (h : Pass n s) (i : Fin n) :
    (∑ j : Fin n, |(((1001/1000:ℝ)^2) • s.cost n) i j| * s.axis j) ≤
      ((s.diag i:ℝ)-1)*s.axis i := by
  have u : 0 < (s.unit:ℝ) := by exact_mod_cast h.unit
  have he := (h.facts i).2
  have g := (Int.cast_le (R := ℝ)).mpr he
  rw [Int.cast_mul,total_cast] at g
  push_cast at g
  simp only [Matrix.smul_apply,smul_eq_mul,Side.cost_entry,abs_mul,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<(1001/1000)^2),
    abs_of_pos (sq_pos_of_pos u),mul_assoc,div_mul_eq_mul_div,← Finset.mul_sum,← Finset.sum_div]
  field_simp
  linarith only [g]

theorem Pass.stable (h : Pass n s) : (s.basis n).Stable := by
  refine ⟨1001/1000,s.P n,by norm_num,Matrix.posSemidef_diagonal_iff.mpr
    (fun i => by positivity),?_⟩
  have hc : s.P n - 1 = diagonal (fun i : Fin n => (s.diag i:ℝ)-1) := by
    rw [← Matrix.diagonal_sub,Matrix.diagonal_one]
    rfl
  rw [hc]
  refine dominance ((1001/1000:ℝ)^2 • s.cost n) ?_ _ (fun i => (s.axis i:ℝ)) ?_ h.bound
  · rw [transpose_smul,Side.cost_transpose]
  · intro i
    exact_mod_cast (h.facts i).1.1

end
end Theory.KitaevCut.Inset.Machine.Shell
