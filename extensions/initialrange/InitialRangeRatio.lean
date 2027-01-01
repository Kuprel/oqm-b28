import InitialRangePascal

/-!
# Geometric comparison of binomial coefficients in the initial range
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InitialRange
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward WalkGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem ratio_step (hj : (j:ℝ) + 1 ≤ s * ((m:ℝ) - j))
    (h : j < m) : coeff m j ≤ coeff m (j+1) * s := by
  have he : coeff m (j+1) * ((j:ℝ)+1) = coeff m j * ((m:ℝ)-j) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq m j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.le,Nat.cast_succ] at e
    exact e
  have hx : 0 < (m:ℝ)-j := sub_pos.mpr (by exact_mod_cast h)
  apply le_of_mul_le_mul_right _ hx
  linarith only [he,mul_le_mul_of_nonneg_left hj (coeff_nonneg m (j+1))]

theorem ratio_all (hs : 0 ≤ s) (hj : j ≤ m)
    (small : (j:ℝ) ≤ s * ((m:ℝ)-j)) (hi : i ≤ j) :
    coeff m (j-i) ≤ coeff m j * s^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : j-(i+1)+1 = j-i := by omega
    have h1 : ((j-(i+1):ℕ):ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (by omega : j-(i+1)+1 ≤ j)
    have h2 : ((j-(i+1):ℕ):ℝ) ≤ (j:ℝ) := by linarith
    have h3 : ((j-(i+1):ℕ):ℝ)+1 ≤ s*((m:ℝ)-((j-(i+1):ℕ):ℝ)) :=
      h1.trans (small.trans (mul_le_mul_of_nonneg_left (by linarith) hs))
    have g := ratio_step h3 (show j-(i+1) < m by omega)
    rw [h] at g
    rw [pow_succ,← mul_assoc]
    exact g.trans (mul_le_mul_of_nonneg_right (ih (by omega)) hs)

theorem coeff_change (h : m ≤ k) (j : ℕ) :
    coeff k (j+1) ≤ coeff m (j+1) + ((k:ℝ) - m) * coeff k j := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    rw [pascal,Nat.cast_succ]
    have hx : 0 ≤ (k:ℝ)-m+1 := by
      have he : (m:ℝ) ≤ k := by exact_mod_cast h
      linarith
    linarith only [ih,mul_le_mul_of_nonneg_left (coeff_inc (Nat.le_succ k) j) hx]

theorem coeff_keep (hs : 0 ≤ s) (hj : j ≤ k)
    (small : (j:ℝ) ≤ s * ((k:ℝ)-j)) (h : m ≤ k) :
    (1 - ((k:ℝ)-m)*s) * coeff k j ≤ coeff m j := by
  cases j with
  | zero =>
    rw [coeff_start,coeff_start]
    have he : (m:ℝ) ≤ k := by exact_mod_cast h
    linarith only [mul_nonneg (sub_nonneg.mpr he) hs]
  | succ j =>
    have g := ratio_all hs hj small (show 1 ≤ j+1 by omega)
    rw [Nat.add_sub_cancel,pow_one] at g
    have he : (m:ℝ) ≤ k := by exact_mod_cast h
    linarith only [coeff_change h j,mul_le_mul_of_nonneg_left g (sub_nonneg.mpr he)]

end
end Theory.KitaevPauli.Ring.InitialRange
