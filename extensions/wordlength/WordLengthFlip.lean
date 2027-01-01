import WordLengthSign

/-! A change of one coordinate commutes with every term controlled by a different bit. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WordLength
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

theorem change_pair (i j : ℕ) (x : V n) :
    swapPair j (X i x) = X i (swapPair j x) := by
  rw [swapPair,XX' j i,XX' (j+1) i];rfl

theorem push_gate_eq (hj : j ≠ i) (u : V n) :
    gate j (push n i u) = push n i (gate j u) := by
  funext z
  simp only [push_at,gate,change_pair i (j+1),X,same_bit hj]

theorem push_bonus_eq (hj : j ≠ i) (u : V n) :
    bonus j (push n i u) = push n i (bonus j u) := by
  funext z
  simp only [push_at,bonus,change_pair i j,X,same_bit hj]

theorem push_gate_loss (hu : Both u) (hw : P0 w) (hc : Cover v w) (i j : ℕ) :
    (gate j (push n i u) - push n i (gate j u)) ⬝ᵥ w ≤ 2 * (u ⬝ᵥ v) := by
  have h1 := max_pair (hu.2.X i) hc
  have h2 := max_pair (((hu.2.X i).X j.succ).X (j+2)) hc
  refine le_trans (b := (X i u + swapPair (j+1) (X i u)) ⬝ᵥ w) ?_ ?_
  · refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (hw z)
    rw [push_at,push_at,Pi.sub_apply,Pi.add_apply]
    apply le_trans (sub_le_self _ ((hu.1.gate j).X i z))
    unfold gate
    split
    · exact le_add_of_nonneg_right ((hu.1.X i).pair _ _)
    · exact le_add_of_nonneg_left (hu.1.X i z)
  · rw [add_dotProduct,two_mul]
    exact add_le_add h1 h2

theorem push_bonus_loss (hu : Both u) (hw : P0 w) (hc : Cover v w) (i j : ℕ) :
    (bonus j (push n i u) - push n i (bonus j u)) ⬝ᵥ w ≤ 2 * (u ⬝ᵥ v) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (max_pair (hu.2.X i) hc)
    (by norm_num : (0:ℝ) ≤ 2))
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_assoc,Pi.sub_apply,push_at,push_at]
  apply mul_le_mul_of_nonneg_right _ (hw z)
  simp only [bonus,change_pair i j,X]
  rcases spin_pm j z with e|e <;> rcases spin_pm j (toggle n i z) with f|f <;>
    rw [e,f] <;> linarith only [hu.1 (toggle n i z)]

end
end Theory.KitaevCut.WordLength
