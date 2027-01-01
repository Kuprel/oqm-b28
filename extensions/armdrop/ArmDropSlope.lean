import ArmDropMinimum

/-! A one-sided variation on the minimizing vector. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmDrop
open Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}

theorem left_step (hu : Good (arm t n) u s) (hc : 0 ≤ c) (h : 0 < x)
    (hm : cost K c t (s^2) ≤ cost K c (t-x) (q (arm (t-x) n) u)) :
    2 * (s*slope u + K*(s^2+c)) ≤ x * weight n := by
  have h1 : Real.exp (2*K*x) * (s^2+c) ≤ q (arm (t-x) n) u+c := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos (2*K*(t-x)))).mp
    rw [← mul_assoc,← Real.exp_add,show 2*K*(t-x)+2*K*x = 2*K*t by ring]
    exact hm
  have h2 := (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (2*K*x)) (show 0 ≤ s^2+c by positivity)).trans h1
  rw [trial hu] at h2
  apply (mul_le_mul_iff_right₀ h).mp
  linarith only [h2]

theorem left_limit {d L N : ℝ} (hd : 0 < d) (hn : 0 < N)
    (h : ∀ x : ℝ, 0 < x → x ≤ d → L ≤ x * N) : L ≤ 0 := by
  by_contra! hl
  have h1 := h (min d (L/(2*N))) (by positivity) (min_le_left _ _)
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 2*N)] at h2
  nlinarith [mul_pos hl hn]

theorem steep (ht : t ∈ Ioc a b) (hu : Good (arm t n) u s) (hc : 0 ≤ c)
    (hm : ∀ x ∈ Icc a b, cost K c t (s^2) ≤ cost K c x (q (arm x n) u)) :
    s*slope u + K*(s^2+c) ≤ 0 := by
  have h1 : 2 * (s*slope u + K*(s^2+c)) ≤ 0 := by
    apply left_limit (sub_pos.mpr ht.1) (weight_pos n)
    intro x hx hd
    exact left_step hu hc hx (hm _ ⟨by linarith,by linarith [ht.2]⟩)
  linarith

end
end Theory.KitaevCut.ArmDrop
