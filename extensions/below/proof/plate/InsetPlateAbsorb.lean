import InsetPlateParity

/-!
# Absorbing the error in the linear equations

For a fixed entry, pay for the linear combination over at most 1024
columns with a piece of the diagonal reserve. Sum this bound over at
most 32768 entries. A separate factor of two is available in the
diagonal reserve.
-/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix Finset
noncomputable section
variable {I J N : Type} [Fintype I] [Fintype J] [Fintype N]
    {σ : I → ℝ} {τ : J → ℝ}

def precise (σ : I → ℝ) (τ : J → ℝ) (E : N → Matrix I J ℝ) :=
  ∀ t i j, σ i * τ j = 1 → |E t i j| ≤ 1/2^88

theorem pay_entry (d a w : ℝ) (h : |d| ≤ 1/2^88) :
    -(2 * (a*d*w)) ≤ 1/2^56 * a^2 + 1/2^120 * w^2 := by
  have hs : d^2 ≤ (1/2^88:ℝ)^2 := sq_le_sq.mpr (h.trans (le_abs_self _))
  have ht := mul_le_mul_of_nonneg_right hs (sq_nonneg w)
  linarith only [ht,sq_nonneg ((1/2^28:ℝ)*a + 2^28*d*w)]

theorem pay_vector (a d : N → ℝ) (w : ℝ) (hn : Fintype.card N ≤ 1024)
    (h : w ≠ 0 → ∀ t, |d t| ≤ 1/2^88) :
    -(2 * ((∑ t, a t * d t) * w)) ≤
      1/2^56 * coeffNorm a + 1/2^109 * w^2 := by
  by_cases hw : w = 0
  · simpa [hw] using mul_nonneg (show (0:ℝ) ≤ 1/2^56 from by positivity) (coeffNorm_nn a)
  have ht := Finset.sum_le_sum (s := univ) (fun t _ => pay_entry (d t) (a t) w (h hw t))
  rw [Finset.sum_neg_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_const,card_univ,nsmul_eq_mul] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  rw [← _root_.mul_assoc]
  have hi : (Fintype.card N:ℝ) ≤ 1024 := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_right (by linarith only [hi]) (sq_nonneg _)

theorem pay_total {E : N → Matrix I J ℝ} {X : Matrix I J ℝ}
    (he : precise σ τ E) (hu : Sector σ τ 1 X)
    (hn : Fintype.card N ≤ 1024) (hm : Fintype.card I * Fintype.card J ≤ 32768)
    (a : N → ℝ) :
    -(2 * innerM (blend a E) X) ≤
      1/2^41 * coeffNorm a + 1/2^109 * innerM X X := by
  have step (i : I) (j : J) :
      -(2 * (blend a E i j * X i j)) ≤
        1/2^56 * coeffNorm a + 1/2^109 * (X i j)^2 := by
    rw [blend_at]
    exact pay_vector a (fun t => E t i j) (X i j) hn (fun h t => he t i j (hu i j h))
  have h := Finset.sum_le_sum (s := univ) (fun i _ =>
    Finset.sum_le_sum (s := univ) (fun j _ => step i j))
  simp only [Finset.sum_neg_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_const,card_univ,nsmul_eq_mul] at h
  rw [inner_diag,innerM]
  refine h.trans (add_le_add ?_ le_rfl)
  have hi : (Fintype.card I:ℝ) * Fintype.card J ≤ 32768 := by exact_mod_cast hm
  rw [← _root_.mul_assoc,← _root_.mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hi]) (coeffNorm_nn a)

end
end Theory.KitaevCut.Inset.Ends.Line
