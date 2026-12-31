import EndpointOrder

/-!
# Comparing survival ratios one step at a time
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Endpoint
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def gain (α : ℝ) (n k : ℕ) := mass α n (k+1) / mass α n k

theorem mass_positive (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) : 0 < mass α n k :=
  div_pos (paths_pos (parameter_pos ha).le n k)
    (pow_pos (factor_pos (parameter_pos ha).le n) k)

theorem gain_pos (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) : 0 < gain α n k :=
  div_pos (mass_positive ha n (k+1)) (mass_positive ha n k)

theorem gain_eq (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    gain α n k = 1 - 2^(n+2) * ((parameter α)^2 / factor (parameter α) n) *
      (back (parameter α) n k / paths (parameter α) n k) := by
  have hs := (parameter_pos ha).le
  have hf := factor_pos hs n
  have hp := paths_pos hs n k
  unfold gain mass
  rw [pow_succ]
  field_simp
  linarith only [balance hs n k]

theorem scale_order (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    x^2/factor x n ≤ y^2/factor y n := by
  have hy := hx.trans hxy
  rw [div_le_div_iff₀ (factor_pos hx n) (factor_pos hy n),factor,factor]
  have h : x*(1+y) ≤ y*(1+x) := by linarith
  have he := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,mul_pow] at he
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ ((n+3:ℕ):ℝ) by positivity)]

theorem Ordered.gain_le (h : Ordered n k) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hb : β ∈ Ioo (0:ℝ) (1/2)) (hab : α < β) : gain α n k ≤ gain β n k := by
  have hx := (parameter_pos hb).le
  have hy := (parameter_pos ha).le
  have hxy := parameter_order ha hab
  rw [gain_eq ha,gain_eq hb]
  apply sub_le_sub_left
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (scale_order hx hxy n) (by positivity))
    (h.compare hx hxy)
    (div_nonneg (back_nonneg hx _ _) (paths_pos hx _ _).le)
    (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (factor_pos hy n).le))

def ratio2 (α : ℝ) (n k : ℕ) := mass α n (2*k+2) / mass α n (2*k)

theorem ratio2_pos (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) : 0 < ratio2 α n k :=
  div_pos (mass_positive ha n _) (mass_positive ha n _)

theorem two_steps (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    ratio2 α n k = gain α n (2*k) * gain α n (2*k+1) := by
  have h := mass_positive ha n (2*k+1)
  rw [ratio2,mul_comm (gain α n (2*k)),gain,gain,div_mul_div_cancel₀ h.ne']

theorem ratio2_compare (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) (h : Ordered n (2*k)) (h' : Ordered n (2*k+1)) :
    ratio2 α n k ≤ ratio2 β n k := by
  rw [two_steps ha,two_steps hb]
  exact mul_le_mul (h.gain_le ha hb hab) (h'.gain_le ha hb hab)
    (gain_pos ha _ _).le (gain_pos hb _ _).le

end
end Theory.KitaevPauli.Ring.Endpoint
