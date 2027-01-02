import QuadraticCountsWeight

/-! An estimate for each pair of counts on a quadratic time window. -/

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

def slack (m : ℕ) := 35200000*(m:ℝ)^6

theorem coefficient_error (hn : 256 ≤ n) (hp : 0 < m) (hm : 4*m^2 ≤ n+3)
    (hi : i ≤ m^2) (hj : j ≤ m^2) :
    |loss n ((n+3)^2) i j - mainTerm n ((n+3)^2) i j| ≤
      slack m * twin ((n+3)^2-1) i j := by
  let l := (n+3)^2-1
  have ie := enough_steps hn hm hi
  have je := enough_steps hn hm hj
  have hi' : i < l := by unfold l;omega
  have hj' : j < l := by unfold l;omega
  have ha := odds_pos hi'
  have hb := odds_pos hj'
  have hs : 0 ≤ scaleAt (odds l i) (odds l j) ^ l :=
    pow_nonneg (zero_le_one.trans (scale_one ha hb)) _
  have ht := weight_cost hn hp hm hi hj
  apply le_of_mul_le_mul_right _ (mul_pos (center_pos hi') (center_pos hj'))
  refine (weighted_error ha hb n ((n+3)^2) i j).trans ?_
  refine (mul_le_mul_of_nonneg_left ht hs).trans ?_
  refine (mul_le_mul_of_nonneg_right (central hi' hj' hp hi hj) (by positivity)).trans_eq ?_
  unfold slack l
  ring

theorem coefficient_bounds (hn : 256 ≤ n) (hp : 0 < m) (hm : 4*m^2 ≤ n+3)
    (hi : i ≤ m^2) (hj : j ≤ m^2) :
    (totalMass n ((n+3)^2)-slack m)*twin ((n+3)^2-1) i j ≤ loss n ((n+3)^2) i j ∧
    loss n ((n+3)^2) i j ≤ (totalMass n ((n+3)^2)+slack m)*twin ((n+3)^2-1) i j := by
  have h := coefficient_error hn hp hm hi hj
  rw [mainTerm,abs_sub_le_iff] at h
  exact ⟨by linarith only [h.2], by linarith only [h.1]⟩

end
end Theory.KitaevPauli.Ring.QuadraticCounts
