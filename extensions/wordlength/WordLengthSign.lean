import WordLengthMark

/-! A prefix sign commutes with all terms except the possible crossing at a single bit. -/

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

theorem pair_cover (hu : Both u) (i : ℕ) : Cover u (swapPair i u) := (hu.2.X i).X (i+1)

theorem pair_dot (h : P0 w) (hu : Both u) (hc : Cover v w) (i j : ℕ) :
    (swapPair j (mark n i u) - mark n i (swapPair j u)) ⬝ᵥ w ≤
      2 * (u ⬝ᵥ v) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (max_pair (pair_cover hu j) hc)
    (by norm_num : (0:ℝ) ≤ 2))
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Pi.sub_apply,mark_at,pair_apply,pair_apply,mark_at,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (h z)
  rcases parity_pm i z with e|e <;> rcases parity_pm i (two n j z) with f|f <;>
    rw [e,f] <;> linarith only [hu.1 (two n j z)]

theorem sign_gate_eq (hi : i ≤ n) (hj : j+2 ≠ i) (u : V n) :
    gate j (mark n i u) = mark n i (gate j u) := by
  funext z
  simp only [gate,mark_at,pair_apply,crossing hi hj]
  split <;> rfl

theorem sign_bonus_eq (hi : i ≤ n) (hj : j+1 ≠ i) (u : V n) :
    bonus j (mark n i u) = mark n i (bonus j u) := by
  funext z
  simp only [bonus,mark_at,pair_apply,crossing hi hj]
  ring

theorem sign_gate_loss (hu : Both u) (hw : P0 w) (hc : Cover v w) (i j : ℕ) :
    (gate j (mark n i u) - mark n i (gate j u)) ⬝ᵥ w ≤ 2 * (u ⬝ᵥ v) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (max_pair (pair_cover hu (j+1)) hc)
    (by norm_num : (0:ℝ) ≤ 2))
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_assoc,Pi.sub_apply,mark_at]
  apply mul_le_mul_of_nonneg_right _ (hw z)
  simp only [gate,mark_at,pair_apply]
  split
  · rw [sub_self];exact mul_nonneg (by norm_num) (hu.1 _)
  · rcases parity_pm i z with e|e <;> rcases parity_pm i (two n (j+1) z) with f|f <;>
      rw [e,f] <;> linarith only [hu.1 (two n (j+1) z)]

theorem sign_bonus_loss (hu : Both u) (hw : P0 w) (hc : Cover v w) (i j : ℕ) :
    (bonus j (mark n i u) - mark n i (bonus j u)) ⬝ᵥ w ≤ 2 * (u ⬝ᵥ v) := by
  have eq : bonus j (mark n i u) - mark n i (bonus j u) =
      swapPair j (mark n i u) - mark n i (swapPair j u) := by
    funext z
    simp only [Pi.sub_apply,bonus,mark_at]
    ring
  rw [eq]
  exact pair_dot hw hu hc i j

end
end Theory.KitaevCut.WordLength
