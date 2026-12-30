import InsetFiniteOverlap
import InsetMatchedExistence

/-!
# Passing a gain bound through two rectangular maps

The gain acts on the small coordinate space. Completion of the square
extends it to the full Gram matrix without inverting the latter.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Ends.Project
open Matrix Galerkin Transfer
open scoped MatrixOrder
noncomputable section
variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

omit [Fintype X] in
theorem pos_pull {E : Matrix I I ℝ} (h : E.PosSemidef) (A : Matrix I X ℝ) :
    (pull A E).PosSemidef := by
  simpa only [pull,conjTranspose_eq_transpose_of_trivial] using
    h.conjTranspose_mul_mul_same A

omit [Fintype I] in
theorem flip {E : Matrix I I ℝ} (h : E.PosSemidef) : Eᵀ = E := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq

theorem remainder [DecidableEq I] {E : Matrix I I ℝ} {P : Matrix I X ℝ}
    {e : Matrix X X ℝ} {C : Matrix X I ℝ} (h : E.PosSemidef)
    (he : e.PosSemidef) (hp : (e - pull P E).PosSemidef) (hc : e * C = Pᵀ * E) :
    (E - pull C e).PosSemidef := by
  have q := (pos_pull h (1-P*C)).add (pos_pull hp C)
  have ht : Cᵀ * e = E * P := by
    simpa only [transpose_mul,transpose_transpose,flip h,flip he] using congrArg Matrix.transpose hc
  convert q using 1
  simp only [pull,transpose_sub,transpose_one,transpose_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  rw [← hc, ← Matrix.mul_assoc E P, ← ht, Matrix.mul_assoc Cᵀ e]
  abel

theorem lift [DecidableEq I] {E : Matrix I I ℝ} {F : Matrix J J ℝ}
    {P : Matrix I X ℝ} {N : Matrix J Y ℝ} {K : Matrix Y X ℝ}
    {e : Matrix X X ℝ} {f : Matrix Y Y ℝ} {d : ℝ}
    (h : E.PosSemidef) (he : e.PosDef)
    (hp : (e - pull P E).PosSemidef) (hn : (f - pull N F).PosSemidef)
    (ht : (d^2 • e - pull (K * e) f).PosSemidef) :
    (d^2 • E - pull (N * K * Pᵀ * E) F).PosSemidef := by
  classical
  obtain ⟨L,hL⟩ := he.isUnit.exists_right_inv
  let C := L * (Pᵀ * E)
  have hc : e * C = Pᵀ * E := by unfold C; rw [← Matrix.mul_assoc,hL,Matrix.one_mul]
  have s := ((remainder h he.posSemidef hp hc).smul (sq_nonneg d)).add
    ((pos_pull ht C).add (pos_pull hn (K * e * C)))
  convert s using 1
  rw [Matrix.mul_assoc (N*K), ← hc]
  simp only [pull,transpose_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_smul,
    Matrix.smul_mul,smul_sub]
  abel

theorem gram_psd {r : ℝ} {p : I → Series} (hr : 0 ≤ r) (h : ∀ i, Weighted r (p i)) :
    (Ends.gram r p).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun x => ?_⟩
  · unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact pair_comm _ _
  · rw [star_trivial,← gram_energy hr h]
    exact sq_nonneg _

end
end Theory.KitaevCut.Inset.Ends.Project
