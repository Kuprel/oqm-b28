import Kitaev.Cut.Pairs

/-! A group contains its complete blocks and only the gaps between consecutive blocks. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset

theorem inner_gaps (f : ℕ → ℝ) {G a b m : ℕ} (h : G = a+b) (hm : 0 < m) :
    ∑ p ∈ range (G*m-b), f p =
    (∑ t ∈ range m, ∑ q ∈ range a, f (G*t+q)) +
    ∑ t ∈ range (m-1), ∑ q ∈ range b, f (G*t+a+q) := by
  cases m with
  | zero => omega
  | succ n =>
    have e : G*(n+1)-b = G*n+a := by rw [Nat.mul_succ]; omega
    rw [e, sum_range_add, gaps' f h, sum_add_distrib, sum_range_succ _ n, Nat.succ_sub_one]
    ring

theorem inner_noise_nonneg {ν δ c y : ℝ} (j : ℕ)
    (hν : 0 ≤ ν) (hd : 0 ≤ δ) (hc : 0 ≤ c) (hy : 0 ≤ y) :
    0 ≤ 800*2^j*(δ*y + ν + 71/800*(ν+δ)) + (c+9*ν-71*(ν+δ)) := by
  have h1 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have h2 : 0 ≤ 800*(2:ℝ)^j*(δ*y+ν) := by positivity
  linarith [mul_le_mul_of_nonneg_right h1 (add_nonneg hν hd)]

theorem inner_noise_mono {ν δ c ν' δ' c' y : ℝ} (j : ℕ)
    (h₁ : ν ≤ ν') (h₂ : ν + δ ≤ ν' + δ') (h₃ : c ≤ c') (hy : 0 ≤ y) (hy' : y ≤ 1) :
    800*2^j*(δ*y+ν + 71/800*(ν+δ)) + (c-71*(ν+δ)) ≤
    800*2^j*(δ'*y+ν' + 71/800*(ν'+δ')) + (c'-71*(ν'+δ')) := by
  have p : 0 ≤ (2:ℝ)^j - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have q : δ*y+ν ≤ δ'*y+ν' := by
    linarith [mul_le_mul_of_nonneg_right h₂ hy, mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hy')]
  linarith [mul_le_mul_of_nonneg_left h₂ p, mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ 2^j)]

end Theory.KitaevCut.Window
