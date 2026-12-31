import SurvivalLimit
import Kitaev.SpinEstimate

/-!
# An integer threshold test for vanishing density

A zero of the density gives a lower bound at every size. For the
converse, the same bound at arbitrarily large sizes suffices.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevPauli.Ring.Survival
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k : ℕ} {a b r s t c d p K x y α β : ℝ}

theorem eighth (n : ℕ) : (1:ℝ)/8 ≤ (1 - 3/(2*((n+3:ℕ):ℝ)))^(n+3) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    let N := n+3
    let x : ℝ := 1-3/(2*N)
    let t : ℝ := 3/(((N:ℝ)+1)*(2*N-3))
    have hN : (3:ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by unfold N; omega)
    have hq : (0:ℝ) < N := by linarith
    have hp : (0:ℝ) < 2*N-3 := by linarith
    have hx : 0 < x := by
      rw [show x = 1-3/(2*N) from rfl,sub_pos,div_lt_iff₀ (by positivity)]
      linarith
    have ht : 0 < t := by unfold t; positivity
    have ha : 1-3/(2*((N+1:ℕ):ℝ)) = x * (1+t) := by
      unfold x t
      push_cast
      field_simp
      ring
    have hb : x * (1+((N+1:ℕ):ℝ)*t) = 1 := by
      unfold x t
      push_cast
      field_simp
      ring
    change 1/8 ≤ (1-3/(2*((N+1:ℕ):ℝ)))^(N+1)
    rw [ha,mul_pow,pow_succ x,mul_assoc]
    have hu := mul_le_mul_of_nonneg_left (one_add_mul_le_pow
      (a := t) (by linarith) (N+1)) hx.le
    rw [hb] at hu
    exact ih.trans (le_mul_of_one_le_right (pow_nonneg hx.le N) hu)

theorem root_window (ha : α ∈ Ioo (0:ℝ) (1/2)) (h : densityE α = 0) (n : ℕ) :
    1/8 ≤ root α n ^ (n+3) := by
  have he := (abs_le.mp (Theory.KitaevPauli.ring_error (Ioo_subset_Icc_self ha) n)).2
  rw [h,mul_zero,sub_zero] at he
  have ht : Real.sqrt 2 ≤ 3/2 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hw := mul_le_mul ht ha.2.le ha.1.le (by norm_num : (0:ℝ) ≤ 3/2)
  have hn : (3:ℝ) ≤ ((n+3:ℕ):ℝ) := by push_cast; linarith
  refine (eighth n).trans (pow_le_pow_left₀ ?_ ?_ _)
  · rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith
  rw [root,sub_le_sub_iff_left,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right (he.trans hw)
    (show (0:ℝ) ≤ ((n+3:ℕ):ℝ) by positivity)]

def Pass (α : ℝ) (n : ℕ) : Prop := ((1:ℝ)/8)^(n+3) ≤ mass α n ((n+3)^2)

theorem pass_of_zero (ha : α ∈ Ioo (0:ℝ) (1/2)) (h : densityE α = 0) (n : ℕ) :
    Pass α n := by
  apply le_trans _ (mass_bounds ha n _).1
  rw [sq (n+3),pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (root_window ha h n) (n+3)

theorem pass_bound (ha : α ∈ Ioo (0:ℝ) (1/2)) (h : Pass α n) : ringE α n ≤ 15/2 := by
  let N := n+3
  let x := root α n
  have hN : 0 < (N:ℝ) := by unfold N; positivity
  have hx : 0 ≤ x := root_nonneg ha n
  have hy : x ≤ 1 := root_le_one ha n
  have hu := h.trans (mass_bounds ha n _).2
  rw [sq (n+3),pow_mul,← mul_pow] at hu
  have he : 1/8 ≤ 2*x^N := (pow_le_pow_iff_left₀ (by norm_num) (by positivity)
    (show N ≠ 0 by unfold N; omega)).mp hu
  have hv := one_add_mul_le_pow (show -2 ≤ 1-x by linarith) N
  have hs : (1+(N:ℝ)*(1-x))*(1/16) ≤ 1 := by
    refine le_trans (mul_le_mul hv (show 1/16 ≤ x^N by linarith)
      (by norm_num) (by have : 0 ≤ 1-x := sub_nonneg.mpr hy; positivity)) ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) hx) (by nlinarith [sq_nonneg (1-x)])
  have ht : (N:ℝ)*(1-x) = 2*ringE α n := by
    change (N:ℝ)*(1-(1-2*ringE α n / N)) = _
    field_simp
    ring
  rw [ht] at hs
  linarith

end
end Theory.KitaevPauli.Ring.Survival
