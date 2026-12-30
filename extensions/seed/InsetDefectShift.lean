import InsetDefectFrame

/-!
# Verifying a one-step inequality with a diagonal shift

The finite comparison includes every pair of coordinates. Nothing is
assumed about a numerical method used to find the storage form.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Defect
open Matrix
noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℝ V]
variable (b : Module.Basis I ℝ V) (A : Bool → V →ₗ[ℝ] V) (c : V →ₗ[ℝ] ℝ)
variable (X : Matrix I I ℝ) (r σ δ : ℝ)

def change (F : LinearMap.BilinForm ℝ V) : LinearMap.BilinForm ℝ V :=
  LinearMap.BilinForm.comp (LinearMap.mul ℝ ℝ) c c +
    F.comp (r • A false) (r • A false) + F.comp (r • A true) (r • A true) - F

def carry (T : Matrix I I ℝ) (X : Matrix I I ℝ) := T * X * Tᵀ

def discrepancy (i j : I) : ℝ :=
  c (b i) * c (b j) + carry (row b (r • A false)) X i j +
    carry (row b (r • A true)) X i j - X i j + if i = j then σ else 0

def Checked : Prop := ∀ i j, |discrepancy b A c X r σ i j| ≤ δ

theorem read (i j : I) : discrepancy b A c X r σ i j =
    change A c r (Matrix.toBilin b X) (b i) (b j) + if i = j then σ else 0 := by
  simp only [discrepancy,change,carry,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.BilinForm.comp_apply,LinearMap.mul_apply',transport,basis_entry]

theorem change_apply (F : LinearMap.BilinForm ℝ V) (x : V) :
    change A c r F x x =
    c x ^ 2 + r^2 * (F (A false x) (A false x) + F (A true x) (A true x)) - F x x := by
  simp only [change,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.BilinForm.comp_apply,
    LinearMap.mul_apply',LinearMap.smul_apply,map_smul,smul_eq_mul]
  ring

variable {b A c X r σ δ}

theorem Checked.step (h : Checked b A c X r σ δ)
    (room : (Fintype.card I : ℝ) * δ ≤ σ) (x : V) :
    c x ^ 2 + r^2 * (Matrix.toBilin b X (A false x) (A false x) +
      Matrix.toBilin b X (A true x) (A true x)) ≤ Matrix.toBilin b X x x := by
  apply sub_nonpos.mp
  rw [← change_apply]
  apply nonpositive b _ _ room
  intro i j
  rw [← read]
  exact h i j

end
end Theory.KitaevCut.Inset.Machine.Defect
