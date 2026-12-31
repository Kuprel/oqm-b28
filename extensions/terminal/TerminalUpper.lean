import TerminalTangent

/-!
# Upper bound for the tangent at every parameter
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Terminal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem shift_bound (i : Fin (n+3)) (ha : 0 ≤ a) (hd : 1+2*Real.exp (-a) ≤ d)
    {v : ℝ → Config n → ℝ} (hv : ∀ s u, v s u ≤ Real.exp s * y)
    (hy : 0 ≤ y) (t : ℝ) (w : Config n) :
    shifted i a t v w ≤ Real.exp t * (d*y) := by
  have hm : Real.exp (-(2*a)) ≤ d :=
    (Real.exp_le_one_iff.mpr (by linarith only [ha])).trans
      (le_trans (by linarith only [Real.exp_pos (-a)]) hd)
  unfold shifted
  split
  · refine (hv _ _).trans ?_
    rw [sub_eq_add_neg,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hy) (Real.exp_pos _).le
  refine (add_le_add (mul_le_mul_of_nonneg_left (hv _ _) (by norm_num)) (hv _ _)).trans ?_
  rw [sub_eq_add_neg,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hy) (Real.exp_pos t).le]

theorem scale_nonneg (hd : 0 ≤ d) (n k j : ℕ) : 0 ≤ scale n k j d := by
  unfold scale
  positivity

theorem tangent_bound (ha : 0 ≤ a) (hd : 1+2*Real.exp (-a) ≤ d) (n k j : ℕ) (t : ℝ)
    (w : Config n) :
    tangent n k j a t w ≤ Real.exp t * scale n k j d := by
  have hd0 : 0 ≤ d := by linarith only [hd,Real.exp_pos (-a)]
  have begin_at (k : ℕ) (t : ℝ) (w : Config n) : tangent n k 0 a t w ≤ Real.exp t * scale n k 0 d := by
    simp only [tangent,debit,entry_initial,scale,Nat.choose_zero_right,Nat.cast_one,pow_zero,
      mul_zero,sub_zero,mul_one]
    rw [add_comm]
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)

  induction k generalizing j t w with
  | zero =>
    cases j with
    | zero => exact begin_at 0 t w
    | succ j =>
      have h0 : debit n 0 (j+1) w = 0 := by
        cases j with
        | zero => simp [debit]
        | succ j => simp [debit,entry_zero]
      simp [tangent,h0,entry_zero,scale]
  | succ k ih =>
    cases j with
    | zero => exact begin_at _ t w
    | succ j =>
      rw [tangent_step,scale_succ,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_add]
      refine add_le_add ?_ (shift_bound i ha hd (ih j) (scale_nonneg hd0 _ _ _) t w)
      unfold plain
      split <;> apply ih

end
end Theory.KitaevPauli.Ring.Terminal
