import WeakArmMix

/-! A second zero constrains both spectral gaps. -/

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

/-- A lower bound for the gap of a squared matrix at its normalized kernel vector. -/
def Gap (A : Mat n) (u : V n) (g : ℝ) :=
  0 ≤ g ∧ ∀ v : V n, u ⬝ᵥ v = 0 → g * (v ⬝ᵥ v) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v)

theorem zero_gap (A : Mat n) (u : V n) : Gap A u 0 := by
  exact ⟨le_rfl,fun _ _ => by rw [zero_mul]; exact dot_self_nonneg _⟩

theorem project {A : Mat n} (hu : Good A u 0) (hg : Gap A u c) (hv : v ⬝ᵥ v = 1) :
    c * (1 - (u ⬝ᵥ v)^2) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  have hp : u ⬝ᵥ (v - (u ⬝ᵥ v) • u) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,hu.unit,mul_one,sub_self]
  have a := hg.2 _ hp
  simp only [mulVec_sub,mulVec_smul,hu.eig,zero_smul,smul_zero,sub_zero,sub_dotProduct,
    dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,hu.unit,hv,dotProduct_comm v u] at a
  linarith only [a]

theorem space (hu : Good (D t n) u 0) (hv : Good (link t h n i) v 0)
    (hg : Gap (D t n) u c ∨ Gap (link t h n i) v c) :
    c * (1 - (u ⬝ᵥ v)^2) ≤ (1-h)^2 := by
  rcases hg with hg|hg
  · have e := project hu hg hv.unit
    have z := hv.eig
    rw [link,add_mulVec,smul_mulVec,zero_smul,add_eq_zero_iff_eq_neg] at z
    rw [z,neg_dotProduct,dotProduct_neg,smul_dotProduct,dotProduct_smul,
      preserve,hv.unit,smul_eq_mul,smul_eq_mul] at e
    linarith only [e]
  · have e := project hv hg hu.unit
    rw [link,add_mulVec,hu.eig,zero_smul,zero_add,smul_mulVec,smul_dotProduct,
      dotProduct_smul,preserve,hu.unit,smul_eq_mul,smul_eq_mul,dotProduct_comm v u] at e
    linarith only [e]

theorem barrier (hd : Lower t d n i) (hh : h ∈ Ioo (0:ℝ) 1)
    (hu : Good (D t n) u 0) (hv : Good (link t h n i) v 0)
    (hg : Gap (D t n) u c ∨ Gap (link t h n i) v c) :
    c*d ≤ (h-d)^2 := by
  have e := (disc hd hh hu hv).2
  have z : d*(1-h)^2 ≤ (h-d)^2 * (1 - (u ⬝ᵥ v)^2) := by linarith only [e]
  have m := mul_le_mul_of_nonneg_left (space hu hv hg) (sq_nonneg (h-d))
  have cp : 0 ≤ c := hg.elim (fun h => h.1) (fun h => h.1)
  apply le_of_mul_le_mul_right _ (pow_pos (sub_pos.mpr hh.2) 2)
  linarith only [m,mul_le_mul_of_nonneg_left z cp]

theorem angle (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hz : u ⬝ᵥ (skip n i *ᵥ v) = 0) :
    (expectation u i)^2 ≤ 1 - (u ⬝ᵥ v)^2 := by
  let y := skip n i *ᵥ u
  have e : y ⬝ᵥ v = 0 := (symm_dot (skip_symm n i) _ _).symm.trans hz
  have k : y ⬝ᵥ y = 1 := (preserve n i u u).trans hu
  have r := dot_self_nonneg (u - (u ⬝ᵥ v) • v - (u ⬝ᵥ y) • y)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm y u,dotProduct_comm v u,dotProduct_comm v y,e,k,hu,hv] at r
  change (u ⬝ᵥ y)^2 ≤ _
  linarith only [r]

end
end Theory.KitaevCut.WeakArm
