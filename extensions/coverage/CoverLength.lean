import CoverRatio

/-!
# A logarithmic necessary lower bound on the walk length
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def minimumLength (n : ℕ) : ℝ :=
  (((n:ℝ)-1)/4)*Real.log (6*(n:ℝ)/85)

theorem exp_comparison (hn : 0 < n) (k : ℕ) :
    1 ≤ fraction n^k * Real.exp ((k:ℝ)*(4/n)) := by
  have h : (0:ℝ) < n := by positivity
  have ht := Real.add_one_le_exp (4/n)
  have he : 1 = fraction n * (4/n+1) := by
    unfold fraction
    field_simp
    ring
  have ha : 1 ≤ fraction n * Real.exp (4/n) :=
    he.trans_le (mul_le_mul_of_nonneg_left ht (fraction_bounds n).1)
  have hk := one_le_pow₀ ha (n:=k)
  rwa [mul_pow,← Real.exp_natCast_mul] at hk

theorem short (hn : 0 < n) (hk : (k:ℝ) ≤ minimumLength (n+1)) :
    85 ≤ 6*((n:ℝ)+1)*fraction n^k := by
  have hp : (0:ℝ) < n := by positivity
  rw [minimumLength,Nat.cast_succ,add_sub_cancel_right] at hk
  have h : (k:ℝ)*(4/n) ≤ Real.log (6*((n:ℝ)+1)/85) := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [hk]
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by positivity)] at he
  have h₁ := (exp_comparison hn k).trans (mul_le_mul_of_nonneg_left he
    (pow_nonneg (fraction_bounds n).1 k))
  linarith only [h₁]

theorem only_high (hn : 1 < n) (hk : 0 < k) (h : (k:ℝ) ≤ minimumLength n)
    (hi : inspected k i) : nextHome n k i < initial n k i := by
  cases n with
  | zero => omega
  | succ n => exact large hi hk (short (by omega) h)

theorem length_needed (hn : 1 < n) (hk : 0 < k) (hi : i ∈ low n k) :
    minimumLength n < k := by
  obtain ⟨he,hg⟩ := at_low.mp hi
  exact lt_of_not_ge fun h => hg.not_gt (only_high hn hk h he)

theorem empty_low (hn : 1 < n) (hk : 0 < k) (h : (k:ℝ) ≤ minimumLength n) :
    ¬(low n k).Nonempty := by
  rintro ⟨i,hi⟩
  exact h.not_gt (length_needed hn hk hi)

theorem no_right (hn : 1 < n) (hk : 0 < k) (h : (k:ℝ) ≤ minimumLength n) :
    right n k = 0 := by
  rw [Odds.right,dite_eq_right (empty_low hn hk h)]

theorem wrong_limit (hn : 1 < n) (hk : 0 < k) (h : (k:ℝ) ≤ minimumLength n) :
    (2-late (n,k))/4 = 1/2 ∧ Odds.amplitude (n,k) = 0 := by
  simp only [late,Odds.amplitude,no_right hn hk h,Nat.zero_sub,share,Nat.cast_zero,zero_div]
  norm_num

end
end Theory.KitaevCut.Cover
