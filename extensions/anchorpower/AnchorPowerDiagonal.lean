import AnchorAngleTest

/-! Controlling the whole spectrum from just the diagonal of the square. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.AnchorPower
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorAngle

theorem upper (hR : Rᵀ = R) (neg : Neg (R*R)) (c : ℝ) (hc : ∀ x, (R*R) x x ≤ c)
    (v : V n) : q R v ≤ 2*c*(v ⬝ᵥ v) := by
  let w : V n := fun x => |v x|
  refine le_trans (le_add_of_nonneg_right (show 0 ≤ q R w from dot_self_nonneg _)) ?_
  rw [q_eq hR,q_eq hR]
  simp only [dotProduct,mulVec,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have e := abs_mul_abs_self (v x)
  rw [← Finset.sum_ite_eq' Finset.univ x (fun _ => 2*c*(v x*v x)) |>.trans
    (ite_eq_left (Finset.mem_univ x))]
  apply Finset.sum_le_sum
  intro y _
  dsimp [w]
  by_cases eq : y = x
  · subst y
    rw [ite_eq_left rfl]
    linarith only [show v x * ((R * R) x x * v x) + |v x| * ((R * R) x x * |v x|) =
      2 * (R * R) x x * (v x * v x) by linear_combination (R * R) x x * e,
      mul_le_mul_of_nonneg_right (hc x) (mul_self_nonneg (v x))]
  · rw [ite_eq_right eq]
    have g : 0 ≤ v x * v y + |v x| * |v y| := by
      rw [← abs_mul]
      linarith only [neg_le_abs (v x * v y)]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (neg x y (Ne.symm eq)) g]

end
end Theory.KitaevCut.AnchorPower
