import WordFractionTotal

/-! When one length stays fixed, the other may grow like n log n. -/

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

theorem exponential (hn : 1 ≤ n) (k : ℕ) :
    Real.exp ((k:ℝ)*(-(4/(n:ℝ)))) ≤ rate n ^ k := by
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (compared_exp hn) _

theorem asymmetric {j k : ℕ} (hn : 1 ≤ n) (hj : 0 < j)
    (h : 4*(k:ℝ) ≤ n * Real.log (n/(4*(j:ℝ)))) : Enough n j k := by
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have r : (0:ℝ) < j := by exact_mod_cast hj
  have e := (Real.add_one_le_exp _).trans (exponential hn j)
  have a : -(Real.log (n/(4*(j:ℝ)))) ≤ (k:ℝ)*(-(4/(n:ℝ))) := by
    rw [mul_neg,neg_le_neg_iff,← mul_div_assoc,div_le_iff₀ p]
    linarith only [h]
  have b := (Real.exp_le_exp.mpr a).trans (exponential hn k)
  rw [Real.exp_neg,Real.exp_log (by positivity),inv_div] at b
  unfold Enough
  rw [mul_neg,← mul_div_assoc,mul_comm (j:ℝ)] at e
  linarith only [b,e]

theorem one_empty (hn : 1 ≤ n) (k : ℕ) : Enough n 0 k ∧ Enough n k 0 := by
  have h : 0 ≤ rate n ^ k := pow_nonneg (rate_nonneg hn) _
  unfold Enough
  rw [pow_zero]
  exact ⟨le_add_of_nonneg_right h,le_add_of_nonneg_left h⟩

theorem either_order (n j k : ℕ) : Enough n j k ↔ Enough n k j := by
  unfold Enough
  rw [add_comm]

theorem unbalanced (hn : 3 ≤ n) (hi : i ≤ n) (j k : ℕ)
    (h : j = 0 ∨ 4*(k:ℝ) ≤ n * Real.log (n/(4*(j:ℝ)))) :
    ¬ badPair (idle n) (move n) (seed n false) (seed n true) i j k ∧
    ¬ badPair (PowerWords.low n) (PowerWords.high n) (seed n false) (seed n true) i j k := by
  apply passes hn hi
  by_cases e : j = 0
  · rw [e]
    exact (one_empty (by omega) k).1
  · exact asymmetric (by omega) (by omega) (h.resolve_left e)

end
end Theory.KitaevCut.WordFraction
