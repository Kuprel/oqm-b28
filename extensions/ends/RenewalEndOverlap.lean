import RenewalEndGram

/-!
# The overlap norm from a finite matrix inequality

Choose x with E x equal to the inner products of the input with the
first family of columns. Completing a square bounds xᵀ E x directly.
The proof does not require square roots of the Gram matrices.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r d : ℝ} {u : Series}
variable {p : I → Series} {q : J → Series} {E : Matrix I I ℝ}
variable {F : Matrix J J ℝ} {B : Matrix J I ℝ}

theorem solve (he : E.PosDef) (y : I → ℝ) : ∃ x, E *ᵥ x = y := by
  classical
  obtain ⟨D,hd⟩ := he.isUnit.exists_right_inv
  exact ⟨D *ᵥ y, by rw [mulVec_mulVec,hd,one_mulVec]⟩

theorem input_bound (hr : 0 ≤ r) (hp : ∀ i, Weighted r (p i))
    (hu : Weighted r u) (he : Covers r p E) {x : I → ℝ}
    (hx : E *ᵥ x = takeInner r p u) : x ⬝ᵥ (E *ᵥ x) ≤ amp r u ^ 2 := by
  have h1 := he.energy hr hp x
  have h2 := pair_bound (amp_ball hu) (amp_ball (build_weighted hr hp x))
  rw [inner_build hr hp hu,← hx] at h2
  nlinarith only [h1,h2,sq_nonneg (amp r u - amp r (build p x))]

structure Overlap (r d : ℝ) (p : I → Series) (q : J → Series)
    (E : Matrix I I ℝ) (F : Matrix J J ℝ) (B : Matrix J I ℝ) : Prop where
  low : 0 ≤ d
  before : ∀ i, Weighted r (p i)
  after : ∀ j, Weighted r (q j)
  solve : E.PosDef
  input : Covers r p E
  output : Covers r q F
  gain : (d^2 • E - pull (B * E) F).PosSemidef

theorem Overlap.bound (ho : Overlap r d p q E F B) (hr : 0 ≤ r) (hu : Weighted r u) :
    AtMost r (d * amp r u) (build q (B *ᵥ takeInner r p u)) := by
  obtain ⟨x,hx⟩ := Ends.solve ho.solve (takeInner r p u)
  have hin := input_bound hr ho.before hu ho.input hx
  have h1 := ho.gain.dotProduct_mulVec_nonneg x
  simp only [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    sub_nonneg,pull,← mulVec_mulVec] at h1
  rw [dotProduct_mulVec x (B * E)ᵀ,← mulVec_transpose,transpose_transpose,
    ← mulVec_mulVec,hx] at h1
  rw [hx] at hin
  have h2 := ho.output.energy hr ho.after (B *ᵥ takeInner r p u)
  have h3 := mul_le_mul_of_nonneg_left hin (sq_nonneg d)
  refine ⟨mul_nonneg ho.low (amp_nonneg _ _),?_⟩
  intro s
  rw [mul_pow]
  exact ((amp_ball (build_weighted hr ho.after _)).bound s).trans
    (h2.trans (h1.trans h3))

end
end Theory.KitaevCut.Renewal.Ends
