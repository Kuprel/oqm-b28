import InsetCrossFactor

/-!
# Choosing the full-space slack without evaluating the large projection
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Ends.Project
open Matrix Galerkin Transfer Finset
open scoped MatrixOrder
noncomputable section
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]

def mass (Z : Matrix I X ℝ) := 1 + ∑ i, ∑ j, Z i j ^ 2

omit [DecidableEq X] in
theorem mass_pos (Z : Matrix I X ℝ) : 0 < mass Z := by
  unfold mass
  positivity

theorem mass_bound (Z : Matrix I X ℝ) :
    (mass Z • (1 : Matrix X X ℝ) - Zᵀ * Z).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun x => ?_⟩
  · simp only [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,
      transpose_sub,transpose_smul,transpose_one,transpose_mul,transpose_transpose]
  rw [star_trivial,sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_smul,← Matrix.mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,sub_nonneg]
  simp only [smul_eq_mul,dotProduct,← pow_two,mass,_root_.add_mul]
  rw [Finset.sum_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (Z i) x

theorem slack {E A : Matrix X X ℝ} {a : ℝ} (Z : Matrix I X ℝ) (ha : 0 < a)
    (hp : (E - (A + a • (1 : Matrix X X ℝ))).PosSemidef) :
    ∃ t : ℝ, 0 < t ∧ (E - (A + t • (Zᵀ * Z))).PosSemidef := by
  have ht := div_pos ha (mass_pos Z)
  refine ⟨_,ht,?_⟩
  convert hp.add ((mass_bound Z).smul ht.le) using 1
  rw [smul_sub,smul_smul,div_mul_cancel₀ _ (mass_pos Z).ne']
  abel

end
end Theory.KitaevCut.Inset.Ends.Project
