import CoverCounts

/-!
# A quotient bound uniform over the inspected columns
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem root_next (hn : 0 < n) (hi : i < k) : 0 < (nextHome n k i:ℝ) := by
  rw [from_next]
  exact positive_home hn hi

theorem bound_column (hi : i < k) (n : ℕ) :
    2*((i:ℝ)+1)*(1 + ((n:ℝ)+1)*fraction n^k) * nextHome (n+1) k i ≤
      3*((k:ℝ)-i)*initial (n+1) k i := by
  have hle : (i:ℝ) < k := by exact_mod_cast hi
  have hf := (fraction_bounds n).1
  have h := mul_le_mul_of_nonneg_left (adjacent (n+1) k i)
    (by positivity : 0 ≤ 1+((n:ℝ)+1)*fraction n^k)
  have g := mul_le_mul_of_nonneg_left (lower n k i)
    (by have := sub_pos.mpr hle;positivity : 0 ≤ 3*((k:ℝ)-i))
  linarith only [h,g]

theorem ratio (hi : inspected k i) (hk : 0 < k) (n : ℕ) :
    6*(1 + ((n:ℝ)+1)*fraction n^k) < 91*quotient (n+1) k i := by
  obtain ⟨ha,hb⟩ := hi
  have hr : i < k := by omega
  have h₁ : 9*(k:ℝ) ≤ 100*(i:ℝ) := by exact_mod_cast ha
  have h₂ : (i:ℝ) < k := by exact_mod_cast hr
  have hp := root_next (Nat.succ_pos n) hr
  rw [quotient,← mul_div_assoc,lt_div_iff₀ hp]
  have hf := (fraction_bounds n).1
  let a := 1 + ((n:ℝ)+1)*fraction n^k
  have h₃ : 0 < a * nextHome (n+1) k i := by unfold a;positivity
  have h₄ : 18*((k:ℝ)-i) < 182*((i:ℝ)+1) := by linarith only [h₁]
  have h₅ := mul_lt_mul_of_pos_right h₄ h₃
  apply (mul_lt_mul_iff_right₀ (show 0 < 3*((k:ℝ)-i) by
    have := sub_pos.mpr h₂
    positivity)).mp
  unfold a at h₅
  linarith only [h₅,bound_column hr n]

theorem large (hi : inspected k i) (hk : 0 < k)
    (hn : 85 ≤ 6*((n:ℝ)+1)*fraction n^k) :
    nextHome (n+1) k i < initial (n+1) k i := by
  have h : 1 < quotient (n+1) k i := by linarith only [ratio hi hk n,hn]
  have ht := root_next (Nat.succ_pos n) (show i < k by have := hi.2;omega)
  rw [quotient,lt_div_iff₀ ht,one_mul] at h
  exact_mod_cast h

end
end Theory.KitaevCut.Cover
