import BondBalanceCurrent

/-! An arm energy comparison on the plane through a vector and its rotation. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.BondBalance
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open Turn MarkedOverlap WeakBond Splice WeakArm
open scoped Topology Real
noncomputable section

variable {n i j m : ℕ} {t a r s p h q d : ℝ} {u v w : V n} {K c b : ℝ}
theorem quadratic (idx : i < n) (hd : Lower t d n i) (hu : Good (D t n) u 0)
    (hv : Good (link t h n i) v 0) (p q : ℝ) :
    0 ≤ (1-d)*(p^2+q^2) - 2*(h-d)*(u ⬝ᵥ v)*p +
      2*(h+d)*((rot n i *ᵥ u) ⬝ᵥ v)*q + (h^2-d) := by
  have e : Good (link t 1 n i) u 0 := by rw [full]; exact hu
  have z := hd (v - p • u - q • (rot n i *ᵥ u))
  rw [mulVec_sub,mulVec_sub,mulVec_smul,mulVec_smul,link_action e,one_smul,
    link_action hv,flip_action e,zero_smul,zero_add,one_smul] at z
  have eu := isometry idx u u
  have zu : (rot n i *ᵥ u) ⬝ᵥ u = 0 := by rw [dotProduct_comm,perp]
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    neg_dotProduct,dotProduct_neg,preserve,eu,hu.unit,hv.unit,perp,zu,
    dotProduct_comm v u,dotProduct_comm v (rot n i *ᵥ u)] at z
  linarith! only [z]

theorem ellipse (idx : i < n) (hd : Lower t d n i) (hh : h ∈ Ioo (0:ℝ) 1)
    (hu : Good (D t n) u 0) (hv : Good (link t h n i) v 0) :
    (h-d)^2*(u ⬝ᵥ v)^2 + (h+d)^2*((rot n i *ᵥ u) ⬝ᵥ v)^2 ≤ (1-d)*(h^2-d) := by
  have a := (WeakArm.disc hd hh hu hv).1
  have l : 0 < 1-d := by nlinarith [hh.1,hh.2]
  have e := quadratic idx hd hu hv ((h-d)*(u ⬝ᵥ v)/(1-d)) (-((h+d)*
    ((rot n i *ᵥ u) ⬝ᵥ v))/(1-d))
  field_simp at e
  linarith! only [e]

theorem sharpened (idx : i < n) (hd : Lower t d n i)
    (hh : h ∈ Ioo (0:ℝ) 1) (hu : Good (D t n) u 0) (hv : Good (link t h n i) v 0)
    (hg : Gap (D t n) u c ∨ Gap (link t h n i) v c) :
    c*(d*(1-h)^2 + (h+d)^2*((rot n i *ᵥ u) ⬝ᵥ v)^2) ≤ (h-d)^2*(1-h)^2 := by
  have cp : 0 ≤ c := hg.elim (fun h => h.1) (fun h => h.1)
  have e : d*(1-h)^2 + (h+d)^2*((rot n i *ᵥ u) ⬝ᵥ v)^2 ≤
      (h-d)^2*(1-(u ⬝ᵥ v)^2) := by linarith! only [ellipse idx hd hh hu hv]
  have l := mul_le_mul_of_nonneg_left e cp
  have k := mul_le_mul_of_nonneg_left (space hu hv hg) (sq_nonneg (h-d))
  linarith! only [l,k]

end
end Theory.KitaevCut.BondBalance
