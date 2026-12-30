import LocusMark

/-!
# A uniform density estimate at every marked index
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Locus
open Return Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k i j L : ℕ} {x y u v e s t r a b p : ℝ}


theorem loss_limit (hn : 0 < n) (hr : 0 < r) (ha : 0 < a)
    (h : a^(2*(n*n)) ≤ (20:ℝ)^n * r^(2*(n*n))) :
    (n:ℝ)*(a-r) ≤ 4*r := by
  have hp : a^n ≤ 5*r^n := by
    by_contra! he
    have h₁ := pow_lt_pow_left₀ he (by positivity) (show 2*n ≠ 0 by positivity)
    rw [mul_pow,← pow_mul,← pow_mul,pow_mul (5:ℝ),show n*(2*n)=2*(n*n) by ring] at h₁
    exact h₁.not_ge (h.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
        (by positivity)))
  have h₁ := one_add_mul_le_pow (a := a/r-1) (by linarith [div_pos ha hr]) n
  rw [add_sub_cancel,div_pow] at h₁
  have h₂ := h₁.trans ((div_le_iff₀ (by positivity)).mpr hp)
  field_simp at h₂
  linarith only [h₂]

theorem signal_bound (hn : 0 < n) (ht : 0 < t) (h : parameter t ∈ row n) :
    (t*signal t n)^2 ≤ 8*(3+t)^2 := by
  have he := uniform_bound hn h
  rw [average_eq ht,div_le_div_iff₀ (by positivity) (pow_pos (mass_pos ht n) _),one_mul,
    mul_comm _ ((20:ℝ)^n)] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left (sandwich ht n (n*n)).2 (by positivity))
  have hw := loss_limit hn (top_pos ht n) (mass_pos ht n) hh
  rw [top,sub_sub_cancel,mass] at hw
  have hu : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith only [hw,mul_le_mul_of_nonneg_right hu (sq_nonneg (3+t)),sq_nonneg (t*signal t n)]

theorem density_bound (hn : 0 < n) (hx : x ∈ row n) :
    2*densityE (physical x)*((n:ℝ)+1) ≤ 49 := by
  obtain ⟨h₁,h₂⟩ := row_mem hn hx
  rcases h₁.eq_or_lt with he|he
  · rw [← he,physical,sub_zero,add_zero,density_half]
    norm_num
  obtain ⟨t,ht,rfl⟩ := find_parameter (show x ∈ Ioo (0:ℝ) 1 from ⟨he,h₂⟩)
  have hw := signal_bound hn ht hx
  have h : t/(2+t)*signal t n ≤ 5 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (t*signal t n - 5*(2+t))]
  have hb := mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (density_nonneg (physical_mem (Ico_subset_Icc_self (row_mem hn hx))))
  have hv := (abs_le.mp (signal_error ht n)).2
  rw [of_parameter ht] at hb ⊢
  change 0 ≤ 2*bulk t at hb
  change 2*bulk t*((n:ℝ)+1) ≤ 49
  have hs : √(2*bulk t*((n:ℝ)+1)) ≤ 7 := by
    rw [Real.sqrt_mul hb]
    linarith only [hv,h]
  exact (Real.sqrt_le_iff.mp hs).2.trans_eq (by norm_num)

end
end Theory.KitaevCut.Locus
