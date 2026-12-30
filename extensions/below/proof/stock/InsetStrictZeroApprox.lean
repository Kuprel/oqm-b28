import InsetStrictZeroCoordinates

/-!
# Accuracy of both controls in the checker coordinates
-/
set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.Inset.Machine.StrictRun
open Guard Matrix
noncomputable section

variable {s : Dyadic.Data} {n : ℕ} {V : Proposal} {t : Trial}

theorem close_row (h : Accepted s n V) (a : Checked s n t) (i : Fin n) :
    |P h (12766/100000) i - approx n t.row i| ≤ 1/2^180 := by
  let z := approx n t.row - P h (12766/100000)
  have hh (j : Fin n) : |rowOp s n z j| ≤ 1/2^221 := by
    unfold z
    rw [map_sub,Pi.sub_apply,row_eq]
    exact a.d1 j
  rw [abs_sub_comm]
  exact (inverse_bd h (by positivity : (0:ℝ) ≤ 1/2^221) (x := z) hh i).trans (by norm_num)

theorem close_col (h : Accepted s n V) (a : Checked s n t) (i : Fin n) :
    |Q h (12766/100000) i - approx n t.col i| ≤ 1/2^180 := by
  let z := approx n t.col - Q h (12766/100000)
  have eq : colOp s n z = colOp s n (approx n t.col) - colOp s n (Q h (12766/100000)) := by
    simp only [z,colOp,Matrix.mulVec_sub]
    abel
  have hh (j : Fin n) : |colOp s n z j| ≤ 1/2^221 := by
    rw [eq,Pi.sub_apply,col_eq]
    exact a.d2 j
  rw [abs_sub_comm]
  exact (column_bd h (by positivity : (0:ℝ) ≤ 1/2^221) hh i).trans (by norm_num)

theorem head_bound (a : Checked s n t) (i : Fin n) : |s.head n (12766/100000) i| ≤ 2 := by
  have c := from_count (a.tests i).2.1
  have hm : 0 < (t.mass:ℝ) := by exact_mod_cast a.pos
  rw [a.head,abs_div,div_le_iff₀ (abs_pos.mpr (by positivity))]
  simp only [abs_mul,abs_pow,abs_of_pos hm]
  have ha := a.lower
  have ht : (23384026197294446691258957323460528314494920687616:ℝ) < (t.mass:ℝ) := by
    norm_num at ha
    exact_mod_cast ha
  norm_num at c ⊢
  linarith only [c,ht]

theorem controls (h : Accepted s n V) (a : Checked s n t) (i : Fin n) :
    |P h (12766/100000) i| ≤ 65 ∧ |Q h (12766/100000) i| ≤ 65 := by
  have aux {x y : ℝ} (h₀ : |x-y| ≤ 1/2^180) (h₁ : |y| ≤ 64) : |x| ≤ 65 := by
    calc
      |x| = |x-y+y| := by rw [sub_add_cancel]
      _ ≤ |x-y|+|y| := abs_add_le _ _
      _ ≤ 1/2^180+64 := add_le_add h₀ h₁
      _ ≤ 65 := by norm_num
  exact ⟨aux (close_row h a i) (a.vector i).1,aux (close_col h a i) (a.vector i).2.1⟩

end
end Theory.KitaevCut.Inset.Machine.StrictRun
