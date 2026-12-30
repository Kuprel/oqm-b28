import ReturnVacuum

/-!
# A threshold for the size of a return
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Return
open Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}

theorem from_small_loss (hn : 0 < n) (hr : 0 < r) (ha : 0 < a)
    (hl : (2*((2*n:ℕ):ℝ))*(a-r) < a) :
    a^(2*(n*n)) < (2:ℝ)^n * r^(2*(n*n)) := by
  have h := one_add_mul_le_pow (a := r/a - 1) (by linarith [div_pos hr ha]) (2*n)
  rw [add_sub_cancel] at h
  have h₁ : (1:ℝ) < 2 * (1+ ((2*n:ℕ):ℝ)*(r/a-1)) := by
    field_simp
    push_cast at hl ⊢
    linarith
  have h₂ : a^(2*n) < 2*r^(2*n) := by
    have hh := h₁.trans_le (mul_le_mul_of_nonneg_left h (by norm_num))
    rw [div_pow,← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul] at hh
    exact hh
  rw [← Nat.mul_assoc,pow_mul _ _ n,pow_mul r _ n,← mul_pow]
  exact pow_lt_pow_left₀ h₂ (by positivity) hn.ne'

theorem to_small_loss (hn : 0 < n) (hr : 0 < r) (ha : 0 < a)
    (h : a^(2*(n*n)) ≤ (4:ℝ)^n * r^(2*(n*n))) :
    (n:ℝ)*(a-r) ≤ a := by
  have hp : a^n ≤ 2*r^n := by
    by_contra! he
    have h₁ := pow_lt_pow_left₀ he (by positivity) (show 2*n ≠ 0 by positivity)
    rw [mul_pow,← pow_mul,← pow_mul,pow_mul (2:ℝ),show (2:ℝ)^2=4 by norm_num,
      show n*(2*n)=2*(n*n) by ring] at h₁
    exact h₁.not_ge h
  have h₁ := one_add_mul_le_pow (a := a/r-1) (by linarith [div_pos ha hr]) n
  rw [add_sub_cancel,div_pow] at h₁
  have h₂ := h₁.trans ((div_le_iff₀ (by positivity)).mpr hp)
  field_simp at h₂
  by_cases le : r ≤ a
  · linarith only [h₂,le]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_ge le))).trans ha.le

end
end Theory.KitaevCut.Return
