import JunctionGapCompanion

/-! The trial vector is nonzero and can be made orthogonal to a prescribed invariant plane. -/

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

theorem value (hv : Good (link t h n i) v 0) :
    q (link t 0 n i) v = h^2 := by
  rw [q,link_action hv,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,preserve,hv.unit]
  ring

theorem plane (hr : Rotation t i R) (hu : Good (D t n) u 0)
    (r s : ℝ) : q (link t 0 n i) (r • u + s • (R *ᵥ u)) =
    (r • u + s • (R *ᵥ u)) ⬝ᵥ (r • u + s • (R *ᵥ u)) := by
  have gu : Good (link t 1 n i) u 0 := by rwa [full]
  have per : (R *ᵥ u) ⬝ᵥ u = 0 := by rw [dotProduct_comm,perp hr]
  rw [q,mulVec_add,mulVec_smul,mulVec_smul,rotated hr gu,link_action gu,one_smul,one_smul]
  simp only [smul_neg,neg_dotProduct,dotProduct_neg,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,preserve,perp hr,per]
  ring

theorem alive (hr : Rotation t i R) (hu : Good (D t n) u 0)
    (hv : Good (link t h n i) v 0) (hh : h ∈ Ioo (0:ℝ) 1) (r s : ℝ) :
    trial R u v r s ≠ 0 := by
  intro e
  rw [trial,sub_sub,sub_eq_zero] at e
  have f := plane hr hu r s
  rw [← e,hv.unit,value hv] at f
  nlinarith [hh.1,hh.2]

theorem orthogonal (hr : Rotation t i R) (hw : 0 < w ⬝ᵥ u) (v : V n) :
    ∃ r s : ℝ, w ⬝ᵥ trial R u v r s = 0 ∧ (R *ᵥ w) ⬝ᵥ trial R u v r s = 0 := by
  let l := w ⬝ᵥ u
  let k := (R *ᵥ w) ⬝ᵥ u
  let e := w ⬝ᵥ v
  let f := (R *ᵥ w) ⬝ᵥ v
  have hd : 0 < l^2 + k^2 := add_pos_of_pos_of_nonneg (pow_pos hw 2) (sq_nonneg k)
  refine ⟨(l*e+k*f)/(l^2+k^2), (l*f-k*e)/(l^2+k^2), ?_⟩
  simp only [trial,dotProduct_sub,dotProduct_smul,smul_eq_mul,skew_dot hr w u,isometry hr]
  change e - _ * l - _ * -k = 0 ∧ f - _ * k - _ * l = 0
  constructor <;> field_simp <;> ring

theorem subspace (hr : Rotation t i R) (hu : Good (D t n) u 0)
    (hv : Good (link t h n i) v 0) (hh : h ∈ Ioo (0:ℝ) 1)
    (hd : Lower t d n i) (hd0 : 0 ≤ d) (hw : 0 < w ⬝ᵥ u)
    (hc : ∀ z, w ⬝ᵥ z = 0 → (R *ᵥ w) ⬝ᵥ z = 0 →
      c * (z ⬝ᵥ z) ≤ q (link t 0 n i) z) : d*c ≤ h^2 := by
  obtain ⟨r,s,hx,hy⟩ := orthogonal hr hw v
  let z := trial R u v r s
  have hp : 0 < z ⬝ᵥ z := (dot_self_nonneg z).lt_of_ne fun e =>
    alive hr hu hv hh r s (dot_self_eq_zero' e.symm)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hc z hx hy) hd0).trans (reciprocal hr hu hv hd r s)

end
end Theory.KitaevCut.JunctionGap
