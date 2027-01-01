import HalfChargeSpace

/-!
# Exact elimination of the other half of a perturbed kernel
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.HalfCharge
open Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

def liftMatrix (t : ℝ) (n i : ℕ) := (slopeAt t n i)⁻¹ * D t n

def small (t : ℝ) (n i : ℕ) := D t n * liftMatrix t n i

theorem commute (t : ℝ) (n i : ℕ) :
    raise n i * slopeAt t n i = slopeAt t n i * raise n i := by
  unfold slopeAt
  rw [mul_add,add_mul,← Matrix.mul_assoc (raise n i) (raise n i),nil,zero_mul,
    Matrix.mul_assoc (D t n),nil,mul_zero,zero_add,add_zero,Matrix.mul_assoc]

theorem reconstruct (ht : 0 < t) (hi : i < n) (hz : z ∈ sector n i) :
    raise n i *ᵥ (liftMatrix t n i *ᵥ z) = z := by
  have e : slopeAt t n i *ᵥ (raise n i *ᵥ (liftMatrix t n i *ᵥ z)) =
      slopeAt t n i *ᵥ z := by
    rw [mulVec_mulVec (liftMatrix t n i *ᵥ z),← commute,← mulVec_mulVec,
      mulVec_mulVec z,liftMatrix,← Matrix.mul_assoc,mul_nonsing_inv _ (invertible ht hi),one_mul]
    rw [slopeAt,add_mulVec,← mulVec_mulVec z (D t n),mem.mp hz,mulVec_zero,zero_add,
      mulVec_mulVec]
  have q := congrArg (fun v => (slopeAt t n i)⁻¹ *ᵥ v) e
  rw [mulVec_mulVec, nonsing_inv_mul _ (invertible ht hi),one_mulVec,
    mulVec_mulVec z (slopeAt t n i)⁻¹,nonsing_inv_mul _ (invertible ht hi),one_mulVec] at q
  exact q

theorem complement (ht : 0 < t) (hi : i < n)
    (hv : D t n *ᵥ v ∈ sector n i) :
    liftMatrix t n i *ᵥ (raise n i *ᵥ v) = v := by
  have e : D t n *ᵥ (raise n i *ᵥ v) = slopeAt t n i *ᵥ v := by
    rw [slopeAt,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,mem.mp hv,add_zero]
  rw [liftMatrix,← mulVec_mulVec,e,mulVec_mulVec,nonsing_inv_mul _ (invertible ht hi),one_mulVec]

theorem closed (ht : 0 < t) (hi : i < n) (hz : z ∈ sector n i) :
    small t n i *ᵥ z ∈ sector n i := by
  have h : slopeAt t n i *ᵥ (liftMatrix t n i *ᵥ z) = D t n *ᵥ z := by
    rw [mulVec_mulVec,liftMatrix,← Matrix.mul_assoc,mul_nonsing_inv _ (invertible ht hi),one_mul]
  rw [slopeAt,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,reconstruct ht hi hz] at h
  rw [mem,small,← mulVec_mulVec]
  exact add_left_cancel (h.trans (add_zero _).symm)

end
end Theory.KitaevCut.HalfCharge
