import InsetJointLimit

/-!
# A rational lower bound for each discount sum

The reciprocal cost at combined run length n is at most
1/(n+2) + 3/2000. In particular the largest cost of a
rectangular block is bounded at its lower corner.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

theorem weight_next (n : ℕ) : weight (n+1) = ratio^2 * (1 + weight n) := by
  induction n with
  | zero => norm_num [weight,sum_range_succ]; ring
  | succ n ih =>
    have step (m : ℕ) : weight (m+1) = weight m + (ratio^2)^(m+2+1) :=
      Finset.sum_range_succ _ (m+2)
    rw [step (n+1)]
    nth_rw 1 [ih]
    rw [step n]
    rw [show n+1+2+1 = n+2+1+1 by omega,pow_succ]
    ring

def allowance (x : ℝ) := 2000*x/(2000+3*x)

theorem allowance_next {x : ℝ} (hx : 0 ≤ x) :
    allowance (x+1) ≤ ratio^2 * (1 + allowance x) := by
  have hr : (2000:ℝ)/2003 ≤ ratio^2 := by norm_num [ratio]
  have hc : 0 ≤ 1 + allowance x := by unfold allowance; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right hr hc)
  unfold allowance
  field_simp
  linarith

theorem lower_weight (n : ℕ) : allowance (n+2) ≤ weight n := by
  induction n with
  | zero => norm_num [allowance,weight,sum_range_succ,ratio]
  | succ n ih =>
    rw [weight_next,Nat.cast_succ,show (n:ℝ)+1+2 = n+2+1 by ring]
    exact (allowance_next (by positivity : 0 ≤ (n:ℝ)+2)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))

theorem lower_corner {n : ℕ} {m : ℝ} (hm : 0 < m) (hle : m ≤ n + 2) :
    allowance m ≤ weight n := by
  apply le_trans _ (lower_weight n)
  unfold allowance
  field_simp
  linarith

theorem price_of_bound {n : ℕ} {x m d : ℝ} (hm : 0 < m) (hle : m ≤ n+2)
    (h : 0 ≤ 2000*m*d-(2000+3*m)*x^2) : x^2/weight n ≤ d := by
  have ha : 0 < allowance m := by unfold allowance; positivity
  apply (div_le_div_of_nonneg_left (sq_nonneg x) ha (lower_corner hm hle)).trans
  unfold allowance
  field_simp
  linarith

end
end Theory.KitaevCut.Inset.Joint
