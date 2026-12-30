import RenewalFormDataLocal

/-!
# Gram matrices of the overlap columns

The columns live in the weighted space. Their coefficients in a
linear combination are indexed by a finite set.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Finset
noncomputable section

variable {I : Type} [Fintype I] {r : ℝ} {u : Series} {p : I → Series}

def build (p : I → Series) (x : I → ℝ) : Series := ∑ i, x i • p i

def takeInner (r : ℝ) (p : I → Series) (u : Series) : I → ℝ := fun i => pair r (p i) u

def gram (r : ℝ) (p : I → Series) : Matrix I I ℝ := Matrix.of fun i j => pair r (p i) (p j)

omit [Fintype I] in
theorem weighted_sum (hr : 0 ≤ r) (hp : ∀ i, Weighted r (p i)) (S : Finset I) :
    Weighted r (∑ i ∈ S, p i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (AtMost.zero r (le_refl 0)).weighted
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (hp a).add ih hr

theorem build_weighted (hr : 0 ≤ r) (hp : ∀ i, Weighted r (p i)) (x : I → ℝ) :
    Weighted r (build p x) :=
  weighted_sum hr (fun i => (hp i).smul (x i)) univ

omit [Fintype I] in
theorem pair_sum (hr : 0 ≤ r) (hu : Weighted r u) (hp : ∀ i, Weighted r (p i))
    (S : Finset I) : pair r u (∑ i ∈ S, p i) = ∑ i ∈ S, pair r u (p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pair,coord]
  | @insert a S ha ih =>
    rw [sum_insert ha,sum_insert ha,pair_add hu (hp a) (weighted_sum hr hp S),ih]

theorem inner_build (hr : 0 ≤ r) (hp : ∀ i, Weighted r (p i)) (hu : Weighted r u)
    (x : I → ℝ) : pair r u (build p x) = x ⬝ᵥ takeInner r p u := by
  rw [build,pair_sum hr hu (fun i => (hp i).smul (x i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [pair_scale,pair_comm u]
  rfl

theorem gram_mul (hr : 0 ≤ r) (hp : ∀ i, Weighted r (p i)) (x : I → ℝ) :
    takeInner r p (build p x) = gram r p *ᵥ x := by
  ext i
  rw [takeInner,inner_build hr hp (hp i),Matrix.mulVec,dotProduct_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [takeInner,gram,of_apply,pair_comm (p j) (p i)]

theorem gram_energy (hr : 0 ≤ r) (hp : ∀ i, Weighted r (p i)) (x : I → ℝ) :
    amp r (build p x) ^ 2 = x ⬝ᵥ (gram r p *ᵥ x) := by
  have ht := build_weighted hr hp x
  rw [← pair_self ht,inner_build hr hp ht,gram_mul hr hp x]

def Covers (r : ℝ) (p : I → Series) (E : Matrix I I ℝ) := (E - gram r p).PosSemidef

theorem Covers.energy {E : Matrix I I ℝ} (he : Covers r p E) (hr : 0 ≤ r)
    (hp : ∀ i, Weighted r (p i)) (x : I → ℝ) :
    amp r (build p x) ^ 2 ≤ x ⬝ᵥ (E *ᵥ x) := by
  unfold Covers at he
  have hx := he.dotProduct_mulVec_nonneg x
  rw [gram_energy hr hp x]
  simpa only [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg] using hx

end
end Theory.KitaevCut.Renewal.Ends
