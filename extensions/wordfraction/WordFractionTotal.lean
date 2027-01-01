import WordFractionPair

/-! The combined length may reach half the natural logarithm of two times the number of bits. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WordFraction
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

open PowerWords
variable {a₁ a₂ : ℝ} {p₁ p₂ : Cube n}

open WordLength
variable {M : Action n} {v₁ v₂ v₃ v₄ : V n}

theorem compared_exp (hn : 1 ≤ n) : Real.exp (-(4/(n:ℝ))) ≤ rate n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  have q : (0:ℝ) < 2*n-1 := by linarith
  have e := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (4:ℝ)/n by positivity)
  rw [Real.exp_neg,rate,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity)]
  rw [mul_comm (Real.exp _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e q.le)
  field_simp
  nlinarith

theorem total {j k : ℕ} (hn : 1 ≤ n)
    (h : 2*((j:ℝ)+k) ≤ Real.log 2*n) : Enough n j k := by
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have t : -(Real.log 2 + Real.log 2) ≤ ((j+k : ℕ):ℝ)*(-(4/(n:ℝ))) := by
    push_cast
    field_simp
    linarith only [h]
  have g := Real.exp_le_exp.mpr t
  rw [Real.exp_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),Real.exp_natCast_mul] at g
  have u := g.trans (pow_le_pow_left₀ (Real.exp_pos _).le (compared_exp hn) _)
  rw [pow_add] at u
  have a : 0 ≤ rate n ^ j := pow_nonneg (rate_nonneg hn) _
  have b : 0 ≤ rate n ^ k := pow_nonneg (rate_nonneg hn) _
  unfold Enough
  by_contra! hlt
  nlinarith only [u,sq_nonneg (rate n ^ j - rate n ^ k),
    mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (show 0 < rate n ^ j + rate n ^ k + 1 by linarith)]

theorem scaled {j k : ℕ} (hn : 1 ≤ n) (h : 1000000 * (j+k) ≤ 346573 * n) :
    Enough n j k := by
  have e : (1000000:ℝ) * (j+k) ≤ 346573 * n := by exact_mod_cast h
  apply total hn
  linarith only [e,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n]

theorem no_negative (hn : 3 ≤ n) (hi : i ≤ n) (j k : ℕ)
    (h : 2*((j:ℝ)+k) ≤ Real.log 2*n) :
    ¬ badPair (idle n) (move n) (seed n false) (seed n true) i j k ∧
    ¬ badPair (PowerWords.low n) (PowerWords.high n) (seed n false) (seed n true) i j k :=
  passes hn hi j k (total (by omega) h)

end
end Theory.KitaevCut.WordFraction
