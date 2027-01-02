import InsertionsForm

/-! With equal weights, the marked part of a normalized step has row sum at most three times the weight. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Insertions
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit Escape
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}

def marks (s : ℝ) (n : ℕ) := mat s n - mat 0 n

theorem sym_marks (s : ℝ) (n : ℕ) : (marks s n)ᵀ = marks s n := by
  rw [marks,transpose_sub,symmetric,symmetric]

theorem split_mat (s : ℝ) (n : ℕ) : mat s n = mat 0 n + marks s n := by
  rw [marks,add_sub_cancel]

theorem pos_mat (hs : 0 ≤ s) (n : ℕ) : Positive (mat s n) := by
  intro u v
  rw [mat,Matrix.smul_apply,smul_eq_mul]
  exact mul_nonneg (by positivity) (kernel_nonneg hs n u v)

theorem pos_marks (hs : 0 ≤ s) (n : ℕ) : Positive (marks s n) := by
  intro u v
  rw [marks,Matrix.sub_apply,sub_nonneg]
  simp only [mat,Matrix.smul_apply,smul_eq_mul,kernel,of_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  unfold idle Survival.jump
  split_ifs <;> linarith

theorem row_zero (n : ℕ) : rows (mat 0 n) 1 := by
  intro u
  have h := stochastic (n:=n) 1 u
  simp only [mulVec,dotProduct,Pi.one_apply,mul_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  rw [h,div_self (by positivity)]

theorem row_marks (hs : 0 ≤ s) (n : ℕ) : rows (marks s n) (3*s) := by
  intro u
  have hh : (marks s n *ᵥ 1) u = ∑ v, marks s n u v := by simp [mulVec,dotProduct]
  rw [← hh,marks,sub_mulVec,Pi.sub_apply]
  simp only [mat,smul_mulVec,Pi.smul_apply,smul_eq_mul,kernel_row,Pi.one_apply,mul_one]
  rw [← mul_sub,← Finset.sum_sub_distrib,inv_mul_le_iff₀ (by positivity)]
  have h (i : Site n) :
      idle s (u.1 i) + Survival.jump s (u.1 i) - (idle 0 (u.1 i) + Survival.jump 0 (u.1 i)) ≤ 3*s := by
    unfold idle Survival.jump
    split <;> linarith
  have hu := Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => h i)
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  push_cast at hu
  exact hu

end
end Theory.KitaevPauli.Ring.Insertions
