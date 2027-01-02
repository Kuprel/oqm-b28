import QuadraticCountsOdds

/-! The central coefficient is a mode of the weighted row. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.QuadraticCounts
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open TiltedReturns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

theorem shift_term (hi : i < l) (hj : j ≤ l) :
    ((j:ℝ)+1)*(term l i (j+1) - term l i j) =
    ((1+odds l i)*((i:ℝ)-j)-1)*term l i j := by
  have h := flow_eq hi hj
  rw [flow,flow,Nat.cast_add,Nat.cast_one] at h
  linarith only [h]

theorem up (hi : i < l) (hj : j < i) : term l i j ≤ term l i (j+1) := by
  have ht : (j:ℝ)+1 ≤ i := by exact_mod_cast hj
  have ha : 0 ≤ (1+odds l i)*((i:ℝ)-j)-1 := by
    nlinarith [odds_pos hi]
  have h := shift_term hi (hj.trans hi).le
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (h.trans_ge (mul_nonneg ha (term_nn hi j))) (by positivity))

theorem down (hi : i < l) (hj : i ≤ j) : term l i (j+1) ≤ term l i j := by
  by_cases hl : j ≤ l
  · have ht : (i:ℝ) ≤ j := by exact_mod_cast hj
    have ha : (1+odds l i)*((i:ℝ)-j)-1 ≤ 0 := by
      nlinarith [odds_pos hi]
    have h := shift_term hi hl
    apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)+1 by positivity)
    linarith only [h,mul_nonpos_of_nonpos_of_nonneg ha (term_nn hi j)]
  · rw [term,Nat.choose_eq_zero_of_lt (show l < j+1 by omega),Nat.cast_zero,zero_mul]
    exact term_nn hi j

theorem mode (hi : i < l) (j : ℕ) : term l i j ≤ term l i i := by
  rcases le_total i j with h|h
  · induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (down hi hj).trans ih
  · exact Nat.decreasingInduction (motive := fun j _ => term l i j ≤ term l i i)
      (fun j hj ih => (up hi hj).trans ih) le_rfl h

end
end Theory.KitaevPauli.Ring.QuadraticCounts
