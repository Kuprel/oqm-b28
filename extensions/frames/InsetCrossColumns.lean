import InsetCrossTensor

/-!
# Projected Gram matrices of the boundary columns
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Theory.KitaevCut.Inset.Ends.Project
open Matrix Galerkin Transfer Finset
open scoped Kronecker
noncomputable section

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
variable {a : Basis I} {b : Basis J} {u : Basis X} {v : Basis Y}
variable {P : Matrix I X ℝ} {N : Matrix J Y ℝ}

theorem Frame.run (p : Frame a u P) (w : Word) : Pᵀ * a.run w = u.run w := by
  induction w with
  | nil => exact p.initial
  | cons c w ih => rw [Basis.run,Basis.run,← Matrix.mul_assoc,p.step,Matrix.mul_assoc,ih]

theorem Frame.column (p : Frame a u P) (l : Bool) (x : X) :
    u.col l x = build (a.col l) (fun i => P i x) := by
  funext w
  simp only [build,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Basis.col,
    ← p.run,Matrix.mul_apply,transpose_apply]

theorem join_build (v : Series) (p : I → Series) (x : I → ℝ) :
    v ⋆ᵣ build p x = build (fun i => v ⋆ᵣ p i) x := by
  change joinLeft v (build p x) = _
  rw [build,map_sum,build]
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

theorem coord_build (r : ℝ) (p : I → Series) (x : I → ℝ) :
    coord r (build p x) = build (fun i => coord r (p i)) x := by
  funext w
  simp only [coord,build,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem columns (p : Frame a u P) (q : Frame b v N) (r : ℝ) (z : X × Y) :
    covector r (u.col true) (v.col false) z =
    build (covector r (a.col true) (b.col false)) (fun w => (P ⊗ₖ N) w z) := by
  rw [covector,p.column,q.column,build_join,coord_build]
  simp only [join_build,coord_build]
  simp only [build,Fintype.sum_prod_type,Finset.smul_sum,
    smul_smul,covector,Matrix.kroneckerMap_apply]

omit [Fintype X] in
theorem gram_build {r : ℝ} (hr : 0 ≤ r) {p : I → Series} (hp : ∀ i, Weighted r (p i))
    (Z : Matrix I X ℝ) :
    gram r (fun z => build p (fun i => Z i z)) = pull Z (gram r p) := by
  ext x y
  simp only [gram,of_apply,pull,Matrix.mul_assoc]
  rw [pair_comm,inner_build hr hp (build_weighted hr hp _),gram_mul hr hp]
  rfl

end
end Theory.KitaevCut.Inset.Ends.Project
