import FarSignAdvance

/-!
# A geometric bound for the sites near the left edge
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.FarSign
open Matrix Finset Set Filter KitaevLimit LogRatio Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem full_sum (ha : 2 ≤ a) (N : ℕ) (hN : a^N ≤ b) :
    (∑ j ∈ range N, a^(j+1)) ≤ 2*b := by
  have hw : (∑ j ∈ range N, a^(j+1)) ≤ 2*a^N := by
    clear hN
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, pow_succ]
      have h := mul_le_mul_of_nonneg_left ha (pow_nonneg (by linarith : 0 ≤ a) N)
      linarith only [h,ih]
  linarith only [hw,hN]

def seed (a b : ℝ) (i : ℕ) : ℝ := if a^(i+1) ≤ b then a^(i+1) else 0

theorem seed_sum (ha : 2 ≤ a) (hb : 0 ≤ b) (N : ℕ) :
    ∑ j ∈ range N, seed a b j ≤ 2*b := by
  induction N with
  | zero => simp only [sum_range_zero]; positivity
  | succ N ih =>
    by_cases h : a^(N+1) ≤ b
    · have h₁ : 1 ≤ a := by linarith
      have he : ∑ j ∈ range (N+1), seed a b j = ∑ j ∈ range (N+1), a^(j+1) := by
        refine sum_congr rfl fun i hi => ?_
        have hi' : i+1 ≤ N+1 := mem_range.mp hi
        exact ite_eq_left ((pow_le_pow_right₀ h₁ hi').trans h)
      exact he.trans_le (full_sum ha _ h)
    · rw [sum_range_succ,seed,ite_eq_right h,add_zero]
      exact ih

theorem seed_nonneg (ha : 2 ≤ a) (b : ℝ) (i : ℕ) : 0 ≤ seed a b i := by
  unfold seed
  split
  · exact pow_nonneg (by linarith) _
  · exact le_rfl

/-- If the sum has an exceptionally large negative value, then at least one
large negative summand comes from beyond the initial geometric range. -/
theorem far (ha : 2 ≤ a) (hK : 0 ≤ K) (hc : 0 ≤ c) (f : ℕ → ℝ)
    (hf : ∀ i < N, |f i| ≤ a^(i+1)*c)
    (hs : (K+2)*N*c < -(∑ i ∈ range N, f i)) :
    ∃ i < N, (N:ℝ) < a^(i+1) ∧ K*c < -f i := by
  by_contra! h
  have hh (i : ℕ) (hi : i ∈ range N) : -f i ≤ (K + seed a N i)*c := by
    by_cases g : a^(i+1) ≤ N
    · rw [seed, ite_eq_left g]
      exact ((neg_le_abs _).trans (hf i (mem_range.mp hi))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) hc)
    · rw [seed, ite_eq_right g, add_zero]
      exact h i (mem_range.mp hi) (not_le.mp g)
  refine hs.not_ge ?_
  rw [← sum_neg_distrib]
  refine (sum_le_sum hh).trans ?_
  rw [← sum_mul, sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [seed_sum ha (Nat.cast_nonneg N) N]) hc

end
end Theory.KitaevCut.FarSign
