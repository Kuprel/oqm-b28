import RowsLimitLabel

/-!
# Quantitative failure of order after any consistent grouping
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.RowsLimit
open KitaevCut UnsolvedTargets ConeLimit Single GreenLimit GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

theorem lift_at (label : Survival.Config n → ι) (w : ι → ℝ) (x : Survival.Config n) :
    lift label w x.1 = count n^2 / 4 * w (label x) := by
  rw [lift,Pi.smul_apply,smul_eq_mul,extend_at]
  simp [mulVec,dotProduct,mark,ite_mul]

theorem compare (label : Survival.Config n → ι) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (ho : ∀ i j, A i j ≤ t * B i j) :
    lift label (A *ᵥ v) ⬝ᵥ product n ≤ t * (lift label (B *ᵥ v) ⬝ᵥ product n) := by
  rw [dotProduct,dotProduct,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : negative x
  · have e : (A *ᵥ v) (label ⟨x,hx⟩) ≤ t * (B *ᵥ v) (label ⟨x,hx⟩) := by
      simp only [mulVec,dotProduct,Finset.mul_sum,← mul_assoc]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ho _ _) (hv i).le
    have s := mul_le_mul_of_nonneg_left e (show 0 ≤ count n^2 / 4 by positivity)
    have h := mul_le_mul_of_nonneg_right s (product_nonneg n x)
    rw [← lift_at, mul_left_comm _ t, ← lift_at] at h
    exact h.trans_eq (mul_assoc _ _ _)
  rw [product_ok _ _ hx,mul_zero,mul_zero,mul_zero]

theorem violation (hn : 10^130 ≤ n+3) (h : Rows label Z V)
    (ha : pencil Z V (arg n (9/20)) * A = 1)
    (hb : pencil Z V (arg n (5/11)) * B = 1)
    (ht : t ∈ Icc (0:ℝ) 1.0055) :
    ∃ i j, t * B i j < A i j := by
  by_contra! ho
  obtain ⟨v,hv,he⟩ := collapsed h
  have l := lower_response hn (lift_supported _ _) (reduced_input h (by norm_num) he ha)
  have r := upper_response hn (reduced_input h (by norm_num) he hb)
  have f := (compare label hv ho).trans (mul_le_mul_of_nonneg_left r.le ht.1)
  have p := product_pos n
  have g := f.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))
  linarith only [l,g,p]

end
end Theory.KitaevPauli.Ring.RowsLimit
