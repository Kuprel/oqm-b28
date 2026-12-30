import RenewalFormTelescope

/-!
# A finite comparison of quadratic expressions

Only the values at columns actually used in the expression have to
be represented. The comparison matrix can be nonsymmetric.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

variable {M D : Type} [Fintype D]

def projected (Q : Quad M) (A : M → D → ℝ) : Matrix D D ℝ :=
  Matrix.of fun i j => ∑ k ∈ Q.support, Q k * (A k.1 i * A k.2 j)

def ZeroTest (Q : Quad M) (A : M → D → ℝ) : Prop :=
  projected Q A + (projected Q A)ᵀ = 0

def Uses (Q : Quad M) (P : M → Prop) : Prop :=
  ∀ k ∈ Q.support, P k.1 ∧ P k.2

theorem projected_pair (Q : Quad M) (A : M → D → ℝ) (x : D → ℝ) :
    x ⬝ᵥ (projected Q A *ᵥ x) =
      ∑ k ∈ Q.support, Q k * ((A k.1 ⬝ᵥ x) * (A k.2 ⬝ᵥ x)) := by
  have hr (i : D) :
      (projected Q A *ᵥ x) i = ∑ k ∈ Q.support, Q k * A k.1 i * (A k.2 ⬝ᵥ x) := by
    simp only [Matrix.mulVec,projected,of_apply,dotProduct,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [dotProduct]
  simp only [hr,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [show A k.1 ⬝ᵥ x = ∑ i, A k.1 i * x i from rfl,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem ZeroTest.zero {Q : Quad M} {A : M → D → ℝ} (ht : ZeroTest Q A)
    {f : M → ℝ} (x : D → ℝ) (hf : Uses Q (fun k => f k = A k ⬝ᵥ x)) :
    atQuad f Q = 0 := by
  have hu : x ⬝ᵥ (projected Q A *ᵥ x) = 0 := by
    have h : x ⬝ᵥ ((projected Q A + (projected Q A)ᵀ) *ᵥ x) = 0 := by
      rw [show projected Q A + (projected Q A)ᵀ = 0 from ht]
      simp
    rw [add_mulVec,dotProduct_add,mulVec_transpose,dotProduct_comm x (x ᵥ* _),
      ← dotProduct_mulVec] at h
    linarith
  rw [projected_pair] at hu
  rw [atQuad,Finsupp.linearCombination_apply,← hu]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨h1,h2⟩ := hf k hk
  exact congrArg (Q k * ·) (congrArg₂ (· * ·) h1 h2)

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
