import PartialBasisTest

/-! A matrix for the explicit orthogonal Walsh reflection on each arm. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.AnchorAngle
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

def W (n : ℕ) : Mat n := LinearMap.toMatrix'
  ({ toFun := walsh n, map_add' := wadd, map_smul' := wscale } : V n →ₗ[ℝ] V n)

theorem apply_W (u : V n) : W n *ᵥ u = walsh n u := by
  rw [W,LinearMap.toMatrix'_mulVec]
  rfl

theorem W_norm (n : ℕ) : (W n)ᵀ * W n = 1 := by
  apply Matrix.mulVec_injective
  ext u j
  have e := ReflectCut.iso (Pi.single j 1) u
  rw [← apply_W,← apply_W,dotProduct_comm _ (W n *ᵥ u),dotProduct_mulVec,
    ← mulVec_transpose,mulVec_mulVec,dotProduct_single_one,single_dotProduct,one_mul] at e
  rw [one_mulVec]
  exact e

theorem W_dual (t : ℝ) (n : ℕ) : Dual t (W n) := by
  refine ⟨mul_eq_one_comm.mp (W_norm n),?_,?_,?_⟩ <;>
    apply Matrix.mulVec_injective <;> funext v <;>
    rw [← mulVec_mulVec,← mulVec_mulVec,apply_W,apply_W]
  · exact wT v
  · exact wL v
  · exact wD t v

theorem transposed (t : ℝ) (n : ℕ) : Dual t (W n)ᵀ := by
  have e := W_dual t n
  have eq (A B : Mat n) (h : W n * A = B * W n) : (W n)ᵀ * B = A * (W n)ᵀ := by
    rw [← Matrix.mul_one ((W n)ᵀ * B),← e.iso,← mul_assoc,mul_assoc _ B,← h,
      ← mul_assoc,W_norm,one_mul]
  exact ⟨by rw [transpose_transpose,W_norm],eq _ _ e.right,eq _ _ e.left,eq _ _ e.charge⟩

theorem vacuum_row (i : Cube n) : W n (vac n) i = f^n := by
  have e := vacuum (Pi.single i (1:ℝ) : V n)
  rw [← apply_W,mulVec_single_one] at e
  simpa [Pi.single_apply] using e

end
end Theory.KitaevCut.AnchorAngle
