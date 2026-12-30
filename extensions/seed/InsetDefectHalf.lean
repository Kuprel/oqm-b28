import InsetDefectSeed

/-!
# Testing just one triangle

With an exactly symmetric proposal X, reflecting the fifteen block
calculations covers both orientations of every pair of coordinates.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Defect
open Matrix
noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℝ V]
variable {b : Module.Basis I ℝ V} {A : Bool → V →ₗ[ℝ] V} {c : V →ₗ[ℝ] ℝ}
variable {X : Matrix I I ℝ} {r σ δ : ℝ}

omit [DecidableEq I] in
theorem carry_symmetric (T : Matrix I I ℝ) (h : Xᵀ = X) : (carry T X)ᵀ = carry T X := by
  simp only [carry,Matrix.transpose_mul,Matrix.transpose_transpose,h,Matrix.mul_assoc]

theorem discrepancy_symmetric (h : Xᵀ = X) (i j : I) :
    discrepancy b A c X r σ i j = discrepancy b A c X r σ j i := by
  have hc (T : Matrix I I ℝ) : carry T X i j = carry T X j i :=
    congrArg (fun M => M j i) (carry_symmetric T h)
  have hx : X i j = X j i := congrArg (fun M => M j i) h
  unfold discrepancy
  rw [hc,hc (row b (r • A true)),hx,mul_comm (c (b i))]
  by_cases eq : i = j
  · subst j
    rfl
  · rw [ite_eq_right eq,ite_eq_right (Ne.symm eq)]

theorem by_blocks {K : Type} [LinearOrder K] (part : I → K) (h : Xᵀ = X)
    (upper : ∀ i j, part i ≤ part j → |discrepancy b A c X r σ i j| ≤ δ) :
    Checked b A c X r σ δ := by
  intro i j
  rcases le_total (part i) (part j) with h₀ | h₀
  · exact upper i j h₀
  rw [discrepancy_symmetric h i j]
  exact upper j i h₀

def block {n : ℕ} (i : Fin (4*n + 2)) : Fin 5 :=
  if i.val < n then 0 else if i.val < 2*n then 1 else if i.val < 3*n then 2
  else if i.val < 3*n + 2 then 3 else 4

theorem residual_triangle {n : ℕ} {b : Module.Basis (Fin (4*n+2)) ℝ V}
    {X : Matrix (Fin (4*n+2)) (Fin (4*n+2)) ℝ} (h : Xᵀ = X)
    (upper : ∀ i j, block (n := n) i ≤ block (n := n) j →
      |discrepancy b A c X r σ i j| ≤ δ) : Checked b A c X r σ δ :=
  by_blocks (block (n := n)) h upper

end
end Theory.KitaevCut.Inset.Machine.Defect
