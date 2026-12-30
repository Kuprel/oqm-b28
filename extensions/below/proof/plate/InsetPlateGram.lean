import InsetPlateAbsorb

/-!
# Matrices on the free directions

A column of an array stores a rectangular matrix. The transpose
product of two such arrays represents their inner product after
taking the same linear combination of both.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section
variable {I J N : Type} [Fintype I] [Fintype J] [Fintype N]

def bundle (X : N → Matrix I J ℝ) : Matrix (I × J) N ℝ :=
  Matrix.of fun i t => X t i.1 i.2

def column (a : N → ℝ) : Matrix N Unit ℝ := Matrix.of fun i _ => a i
def paired (X Y : N → Matrix I J ℝ) := (bundle X)ᵀ * bundle Y
def score (a : N → ℝ) (G : Matrix N N ℝ) := box G 1 (column a)
def reflect (G : Matrix N N ℝ) := (1/2 : ℝ) • (G + Gᵀ)

variable (a : N → ℝ) (X Y : N → Matrix I J ℝ) (G H : Matrix N N ℝ)

omit [Fintype I] [Fintype J] in
theorem bundle_mul (i : I) (j : J) :
    (bundle X * column a) (i,j) () = blend a X i j := by
  simp only [bundle,column,Matrix.mul_apply,Matrix.of_apply,blend_at,_root_.mul_comm]

theorem paired_score : score a (paired X Y) = innerM (blend a X) (blend a Y) := by
  rw [score,box_linear,Matrix.mul_one,paired,Matrix.mul_assoc,move_left,transpose_transpose,
    inner_comm]
  simp only [innerM,Fintype.sum_prod_type,Fintype.sum_unique,(show (default : Unit) = () from rfl),bundle_mul]

theorem score_transpose : score a Gᵀ = score a G := by
  rw [score,score,box_linear,box_linear,Matrix.mul_one,Matrix.mul_one,move_left,
    transpose_transpose,inner_comm]

theorem score_add : score a (G+H) = score a G + score a H :=
  box_add_left _ _ _ _

theorem score_sub : score a (G-H) = score a G - score a H :=
  box_sub_left _ _ _ _

theorem score_smul (r : ℝ) : score a (r • G) = r * score a G :=
  box_scalar_left _ _ _ _

theorem score_one [DecidableEq N] : score a (1 : Matrix N N ℝ) = coeffNorm a := by
  rw [score,box_linear,Matrix.one_mul,Matrix.mul_one,inner_diag]
  simp only [column,Matrix.of_apply,coeffNorm,Fintype.sum_unique]

theorem score_reflect : score a (reflect G) = score a G := by
  rw [reflect,score_smul,score_add,score_transpose]
  ring

theorem score_gap [DecidableEq N] {r : ℝ}
    (h : (reflect G - r • (1 : Matrix N N ℝ)).PosSemidef) :
    r * coeffNorm a ≤ score a G := by
  have hh : 0 ≤ score a (reflect G - r • (1 : Matrix N N ℝ)) :=
    box_nn h Matrix.PosSemidef.one _
  rw [score_sub,score_reflect,score_smul,score_one] at hh
  exact sub_nonneg.mp hh

end
end Theory.KitaevCut.Inset.Ends.Line
