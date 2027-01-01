import WeakArmEnergy

/-! Comparing two singular strengths at the same bond. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WeakArm
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h q : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}


variable {d : ℝ}

theorem link_action (hv : Good (link t h n i) v 0) :
    link t 0 n i *ᵥ v = h • (skip n i *ᵥ v) := by
  rw [WeakBond.split t h,add_mulVec,hv.eig,zero_smul,zero_add,smul_mulVec]

theorem preserve (n i : ℕ) (u v : V n) :
    (skip n i *ᵥ u) ⬝ᵥ (skip n i *ᵥ v) = u ⬝ᵥ v := by
  rw [← symm_dot (skip_symm n i),mulVec_mulVec,skip_square,one_mulVec]

theorem quadratic (hd : Lower t d n i) (hu : Good (D t n) u 0)
    (hv : Good (link t h n i) v 0) (r : ℝ) :
    0 ≤ (1-d)*r^2 - 2*(h-d)*(u ⬝ᵥ v)*r + (h^2-d) := by
  have e : Good (link t 1 n i) u 0 := by rw [full]; exact hu
  have z := hd (v - r • u)
  rw [mulVec_sub,mulVec_smul,link_action e,one_smul,link_action hv] at z
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    preserve,hu.unit,hv.unit,dotProduct_comm v u] at z
  linarith! only [z]

theorem disc (hd : Lower t d n i) (hh : h ∈ Ioo (0:ℝ) 1)
    (hu : Good (D t n) u 0) (hv : Good (link t h n i) v 0) :
    d ≤ h^2 ∧ (h-d)^2 * (u ⬝ᵥ v)^2 ≤ (1-d)*(h^2-d) := by
  have bound : d ≤ h^2 := by linarith only [quadratic hd hu hv 0]
  have l : 0 < 1-d := by nlinarith [hh.1,hh.2]
  refine ⟨bound,?_⟩
  have e := quadratic hd hu hv ((h-d)*(u ⬝ᵥ v)/(1-d))
  field_simp at e
  nlinarith only [e]

theorem strict (ht : 0 < t) (idx : i < n) (hd : Lower t d n i) (hh : h ∈ Ioo (0:ℝ) 1)
    (hu : Good (D t n) u 0) (hv : Good (link t h n i) v 0) :
    d < h^2 := by
  obtain ⟨a,b⟩ := disc hd hh hu hv
  have c := WeakBond.inner ht ⟨hh.1,hh.2.le⟩ idx hu hv
  have k : 0 < h-d := by nlinarith [hh.1,hh.2]
  exact a.lt_of_ne fun eq => by
    rw [← eq,sub_self,mul_zero] at b
    exact (mul_pos (pow_pos k 2) (pow_pos c 2)).not_ge b

end
end Theory.KitaevCut.WeakArm
