import FarSignSpin

/-!
# Moving the flipped bit one place at a time
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.FarSign
open Matrix Finset Set Filter KitaevLimit LogRatio Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem advance (n i : ℕ) (x : Cube n) :
    edge n i (flip n i x) = flip n (i+1) x := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero =>
      rcases x with x|x
      · exact congrArg (@Sum.inl (Cube n) (Cube n)) (flip_first n x).symm
      · exact congrArg (@Sum.inr (Cube n) (Cube n)) (flip_first n x).symm
    | succ i =>
      rcases x with x|x
      · exact congrArg (@Sum.inl (Cube n) (Cube n)) (ih i x)
      · exact congrArg (@Sum.inr (Cube n) (Cube n)) (ih i x)

def bound (z : ℝ) := Real.exp (35*z)

theorem two_le (hz : 1 ≤ z) : 2 ≤ bound z := by
  unfold bound
  linarith [Real.add_one_le_exp (35*z)]

variable {v : Cube (n+1) → ℝ}

theorem step (hw : Window z r) (hv : Good (D r (n+1)) v s) (hi : i < n) (x : Cube n) :
    kept v (flip n (i+1) x) ≤ bound z * kept v (flip n i x) := by
  rw [← advance]
  exact one_flip hw hv (Nat.succ_lt_succ hi) (Sum.inl (flip n i x))

theorem walk (hw : Window z r) (hv : Good (D r (n+1)) v s) (hi : i ≤ n) (x : Cube n) :
    kept v (flip n i x) ≤ bound z ^ (i+1) * added v x := by
  induction i with
  | zero =>
    rw [pow_one,flip_first]
    exact (left_right hw hv x).1
  | succ i ih =>
    refine (step hw hv hi x).trans ?_
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le

theorem walk_abs (hw : Window z r) (hv : Good (D r (n+1)) v s) (hi : i ≤ n) (x : Cube n) :
    |act n i (kept v) x| ≤ bound z ^ (i+1) * added v x := by
  unfold act
  rw [abs_mul,sign_abs,one_mul,abs_of_nonneg (show 0 ≤ kept v (flip n i x) from hv.nonneg _)]
  exact walk hw hv hi x

theorem summand_abs {u : Cube n → ℝ} (hu : ∀ x, 0 ≤ u x) (hw : Window z r)
    (hv : Good (D r (n+1)) v s) (hi : i ≤ n) :
    |summand i u v| ≤ bound z ^ (i+1) * (u ⬝ᵥ added v) := by
  unfold summand dotProduct
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun x _ => ?_))
  rw [abs_mul,abs_of_nonneg (hu x),mul_comm (u x),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (walk_abs hw hv hi x) (hu x)

end
end Theory.KitaevCut.FarSign
