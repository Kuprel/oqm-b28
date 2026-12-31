import FarSignGeometric

/-!
# Separation for increasing pairs of roots
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.FarSign
open Matrix Finset Set Filter KitaevLimit LogRatio Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Cube n → ℝ} {v : Cube (n+1) → ℝ}

theorem cross_abs (hu : ∀ x, 0 ≤ u x) (hw : Window z r)
    (hv : Good (D r (n+1)) v s) :
    |(direction n *ᵥ u) ⬝ᵥ kept v| ≤ 2 * bound z ^ (n+1) * (u ⬝ᵥ added v) := by
  have hc : 0 ≤ u ⬝ᵥ added v := sum_nonneg fun x _ => mul_nonneg (hu x) (hv.nonneg _)
  rw [decomposition]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i hi => summand_abs hu hw hv (Nat.le_of_lt_succ
    (mem_range.mp hi)))).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (full_sum (two_le hw.hz) _ le_rfl) hc

theorem separation (ht : 0 < t) (htr : t < r) (hw : Window z r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    r ≤ (r-t) * (2 * bound z ^ (n+1)) := by
  have h₁ := gap_pair ht hu hv
  have h₂ := (neg_le_abs _).trans (cross_abs hu.nonneg hw hv)
  apply le_of_mul_le_mul_right _ (added_pos ht hw.ht.1 hu hv)
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr htr.le)]

theorem far_site (ht : 0 < t) (hw : Window z r) (hK : 0 ≤ K)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0)
    (he : severe n (K+2) t r u v) :
    ∃ i ≤ n, (n:ℝ)+1 < bound z ^ (i+1) ∧ K * (u ⬝ᵥ added v) < -summand i u v := by
  have h := he.2.1
  rw [decomposition] at h
  have f := far (N := n+1) (two_le hw.hz) hK (added_pos ht hw.ht.1 hu hv).le
    (fun i => summand i u v)
    (fun _ hi => summand_abs hu.nonneg hw hv (Nat.le_of_lt_succ hi)) (by simpa using h)
  simpa only [Nat.lt_succ_iff, Nat.cast_add, Nat.cast_one] using f

end
end Theory.KitaevCut.FarSign
