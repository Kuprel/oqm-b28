import AnchorPowerShift

/-! A strict decrease off the kernel and conservation of the overlap. -/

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

def advance (t : ℝ) (n : ℕ) (v : V n) : V n :=
  (shift t n)⁻¹ • (step t n *ᵥ v)

theorem form (t : ℝ) (n : ℕ) (v : V n) :
    advance t n v = v - (shift t n)⁻¹ • ((D t n * D t n) *ᵥ v) := by
  rw [advance,step,sub_mulVec,smul_sub,smul_mulVec,one_mulVec,
    smul_smul,inv_mul_cancel₀ (shift_pos t n).ne',one_smul]

theorem fixed (ht : 0 < t) (hu : Good (D t n) u 0) (v : V n) :
    u ⬝ᵥ advance t n v = u ⬝ᵥ v := by
  rw [form,dotProduct_sub,dotProduct_smul,← mulVec_mulVec,symm_dot (site ht _).dsym,hu.eig]
  simp

theorem descent (ht : 0 < t) (v : V n) :
    advance t n v ⬝ᵥ advance t n v + 2 * (shift t n)⁻¹ ^ 2 * q (D t n) v ≤ v ⬝ᵥ v := by
  let H := D t n * D t n
  have e : (H *ᵥ v) ⬝ᵥ (H *ᵥ v) ≤ 2 * (shift t n - 1) * q (D t n) v := by
    unfold H
    rw [← mulVec_mulVec]
    exact control ht n _
  rw [form]
  change (v - (shift t n)⁻¹ • (H *ᵥ v)) ⬝ᵥ (v - (shift t n)⁻¹ • (H *ᵥ v)) + _ ≤ _
  rw [dotProduct_sub,sub_dotProduct,sub_dotProduct,dotProduct_smul,smul_dotProduct,
    smul_dotProduct,dotProduct_smul, dotProduct_comm (H *ᵥ v) v,
    show v ⬝ᵥ (H *ᵥ v) = q (D t n) v from (q_eq (site ht _).dsym v).symm]
  simp only [smul_eq_mul]
  have hi := inv_mul_cancel₀ (shift_pos t n).ne'
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (shift t n)⁻¹),
    congrArg (fun a : ℝ => 2 * (shift t n)⁻¹ * q (D t n) v * a) hi]

end
end Theory.KitaevCut.AnchorPower
