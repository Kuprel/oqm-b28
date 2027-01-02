import BondBalanceLink

/-! A partner at the negative strength and an exact mixed identity. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.BondBalance
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open Turn MarkedOverlap WeakBond Splice WeakArm
open scoped Topology Real
noncomputable section

variable {n i j m : ℕ} {t a r s p h q d : ℝ} {u v w : V n} {K c b : ℝ}
theorem flip_action (hv : Good (link t h n i) v s) :
    link t 0 n i *ᵥ (rot n i *ᵥ v) =
      -(s • (rot n i *ᵥ v) + h • (skip n i *ᵥ (rot n i *ᵥ v))) := by
  have e : link t 0 n i * rot n i = -(rot n i * link t 0 n i) := by
    rw [reverse,neg_neg]
  rw [mulVec_mulVec,e,neg_mulVec,← mulVec_mulVec,WeakBond.split t h,add_mulVec,hv.eig,
    smul_mulVec,mulVec_add,mulVec_smul,mulVec_smul,mulVec_mulVec,commute,← mulVec_mulVec]

theorem partner (hv : Good (link t h n i) v s) :
    link t (-h) n i *ᵥ (rot n i *ᵥ v) = (-s) • (rot n i *ᵥ v) := by
  have e := flip_action hv
  rw [WeakBond.split t (-h),add_mulVec,smul_mulVec] at e
  rw [neg_smul,neg_add] at e
  rw [neg_smul]
  exact add_right_cancel e

theorem mixed (ht : 0 < t) (hu : Good (D t n) u 0) (hv : Good (link t h n i) v s) :
    (1+h) * (u ⬝ᵥ (skip n i *ᵥ (rot n i *ᵥ v))) = -s * (u ⬝ᵥ (rot n i *ᵥ v)) := by
  have e := congrArg (fun w => u ⬝ᵥ w) (partner hv)
  rw [link,add_mulVec,smul_mulVec,dotProduct_add,symm_dot (site ht n).dsym,hu.eig,
    zero_smul,zero_dotProduct,zero_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    sub_neg_eq_add] at e
  exact e

theorem vanishing (ht : 0 < t) (hh : 0 < h) (hu : Good (D t n) u 0)
    (hv : Good (link t h n i) v 0) :
    u ⬝ᵥ (skip n i *ᵥ (rot n i *ᵥ v)) = 0 := by
  have e := mixed ht hu hv
  rw [neg_zero,zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

end
end Theory.KitaevCut.BondBalance
