import JunctionGapPlane

/-! Convert the two arm gap estimates to positive semidefinite inequalities. -/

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

def excited (A : Mat n) (u : V n) (a c : ℝ) : Prop :=
  ∀ v : V n, u ⬝ᵥ v = 0 → (a^2+c) * (v ⬝ᵥ v) ≤ q A v

def project (u : V n) := vecMulVec u u

theorem project_symm (u : V n) : (project u)ᵀ = project u := by
  ext i j
  rw [transpose_apply, project,vecMulVec_apply,vecMulVec_apply,mul_comm]

theorem project_mul (u v : V n) :
    project u *ᵥ v = (u ⬝ᵥ v) • u := by
  ext j
  simp only [project,mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem project_bound (hu : u ⬝ᵥ u = 1) : (1 - project u).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  refine ⟨?_,?_⟩
  · show (1 - project u)ᵀ = 1 - project u
    rw [transpose_sub,transpose_one,project_symm]
  · intro v
    rw [star_trivial, sub_mulVec,one_mulVec,project_mul]
    have e := dot_self_nonneg (v - (u ⬝ᵥ v) • u)
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      hu,dotProduct_comm v u] at e ⊢
    linarith only [e]

def residual (A : Mat n) (u : V n) (a c : ℝ) :=
    A * A - (a^2+c) • (1 : Mat n) + c • project u

theorem residual_psd {A : Mat n} (hs : Aᵀ = A) (hu : Good A u a)
    (he : excited A u a c) : (residual A u a c).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec,isHermitian_iff_isSymm]
  refine ⟨?_,?_⟩
  · show (residual A u a c)ᵀ = residual A u a c
    rw [residual,transpose_add,transpose_sub,transpose_mul,hs,transpose_smul,
        transpose_one,transpose_smul,project_symm]
  · intro v
    rw [star_trivial,residual,add_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,
      project_mul,dotProduct_add,dotProduct_sub,← q_eq hs]
    have hp : u ⬝ᵥ (v - (u ⬝ᵥ v) • u) = 0 := by
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,hu.unit,mul_one,sub_self]
    have f := he _ hp
    have w : (A *ᵥ v) ⬝ᵥ u = a * (u ⬝ᵥ v) := by
      rw [dotProduct_comm,symm_dot hs,hu.eig,smul_dotProduct,smul_eq_mul]
    have w' : u ⬝ᵥ (A *ᵥ v) = a * (u ⬝ᵥ v) := by rw [dotProduct_comm,w]
    simp only [q,mulVec_sub,mulVec_smul,hu.eig,sub_dotProduct,dotProduct_sub,
      smul_dotProduct,dotProduct_smul,smul_eq_mul,hu.unit,w,w',dotProduct_comm v u] at f ⊢
    linarith only [f]

end
end Theory.KitaevCut.JunctionGap
