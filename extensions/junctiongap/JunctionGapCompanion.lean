import JunctionGapRotation

/-! A second zero supplies an upper Rayleigh bound on a three-dimensional space. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.JunctionGap
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

def trial (R : Mat n) (u v : V n) (r s : ℝ) :=
  v - r • u - s • (R *ᵥ u)

def mate (R : Mat n) (u v : V n) (h r s : ℝ) :=
  h • u - r • v - s • (R *ᵥ v)

theorem first_norm (hr : Rotation t i R) (hu : Good (D t n) u 0)
    (hv : Good (link t h n i) v 0) (r s : ℝ) :
    q (link t 0 n i) (trial R u v r s) =
    mate R u v h r s ⬝ᵥ mate R u v h r s := by
  have gu : Good (link t 1 n i) u 0 := by rwa [full]
  rw [q,trial,mate,mulVec_sub,mulVec_sub,mulVec_smul,mulVec_smul,rotated hr gu,
    link_action gu,link_action hv,one_smul,one_smul]
  simp only [smul_neg,sub_neg_eq_add,sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,preserve,isometry hr,hu.unit,hv.unit,
    perp hr,skew_dot hr v u,skew_dot hr u v]
  rw [dotProduct_comm (R *ᵥ v) u,skew_dot hr u v, dotProduct_comm (R *ᵥ v) v,perp hr,
    dotProduct_comm (R *ᵥ u) u,perp hr]
  ring

theorem second_norm (hr : Rotation t i R) (hu : Good (D t n) u 0)
    (hv : Good (link t h n i) v 0) (r s : ℝ) :
    q (link t 0 n i) (mate R u v h r s) =
    h^2 * (trial R u v r s ⬝ᵥ trial R u v r s) := by
  have gu : Good (link t 1 n i) u 0 := by rwa [full]
  rw [q,trial,mate,mulVec_sub,mulVec_sub,mulVec_smul,mulVec_smul,mulVec_smul,rotated hr hv,
    link_action gu,link_action hv,one_smul]
  simp only [smul_neg,sub_neg_eq_add,sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,preserve,isometry hr,hu.unit,hv.unit,
    perp hr,skew_dot hr v u,skew_dot hr u v]
  rw [dotProduct_comm (R *ᵥ v) u,skew_dot hr u v, dotProduct_comm (R *ᵥ v) v,perp hr,
    dotProduct_comm (R *ᵥ u) u,perp hr]
  ring

theorem reciprocal (hr : Rotation t i R) (hu : Good (D t n) u 0)
    (hv : Good (link t h n i) v 0) (hd : Lower t d n i) (r s : ℝ) :
    d * q (link t 0 n i) (trial R u v r s) ≤ h^2 * (trial R u v r s ⬝ᵥ trial R u v r s) := by
  rw [first_norm hr hu hv,← second_norm hr hu hv]
  exact hd _

end
end Theory.KitaevCut.JunctionGap
