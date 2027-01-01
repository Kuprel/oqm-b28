import WordFractionLong

/-! Exact checks of the retained fractions at 503 sites. -/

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

theorem balanced_502 : Enough 502 87 87 := by
  norm_num [Enough,rate]

set_option exponentiation.threshold 1000 in
theorem asymmetric_502 : Enough 502 1 609 := by
  norm_num [Enough,rate]

theorem sample (hi : i ≤ 502) (j k : ℕ)
    (h : j+k ≤ 174 ∨ (j ≤ 1 ∧ k ≤ 609) ∨ (k ≤ 1 ∧ j ≤ 609)) :
    ¬ badPair (idle 502) (move 502) (seed 502 false) (seed 502 true) i j k ∧
    ¬ badPair (PowerWords.low 502) (PowerWords.high 502)
      (seed 502 false) (seed 502 true) i j k := by
  apply passes (by decide : 3 ≤ 502) hi
  have hp := rate_nonneg (by decide : 1 ≤ 502)
  have hq := rate_le 502
  have f : ∀ a b : ℕ, b ≤ a → rate 502 ^ a ≤ rate 502 ^ b :=
    fun _ _ e => pow_le_pow_of_le_one hp hq e
  rcases h with h | h | h
  · have a : 1 ≤ rate 502 ^ 87 + rate 502 ^ 87 := balanced_502
    have b : (rate 502 ^ 87)^2 ≤ rate 502 ^ j * rate 502 ^ k := by
      rw [← pow_add,← pow_mul]
      exact f _ _ (by omega)
    have c := pow_nonneg hp j
    have d := pow_nonneg hp k
    unfold Enough
    by_contra! e
    nlinarith only [sq_nonneg (rate 502 ^ j-rate 502 ^ k),b,
      mul_neg_of_neg_of_pos (sub_neg.mpr e)
        (show 0 < rate 502 ^ j + rate 502 ^ k + 1 by linarith),
      mul_nonneg (show 0 ≤ 2*rate 502 ^ 87-1 by linarith)
        (show 0 ≤ 2*rate 502 ^ 87+1 by linarith)]
  · exact LE.le.trans asymmetric_502 (add_le_add (f 1 j h.1) (f 609 k h.2))
  · exact (either_order _ _ _).mpr
      (LE.le.trans asymmetric_502 (add_le_add (f 1 k h.1) (f 609 j h.2)))

end
end Theory.KitaevCut.WordFraction
