import WalkInteger

/-!
# An integer coefficient test for a single transition
-/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace Theory.KitaevCut.Walk
open Splice _root_.Theory.KitaevCut.Localization Descent Filter Matrix Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}

def Pass (n m : ℕ) : Prop :=
  ∀ i ≤ 2*m, 0 ≤ (form n m).coeff i

theorem pass_nonneg (h : Pass n m) (ht : 0 ≤ t) : 0 ≤ pair t n m := by
  rw [← eval_form, InverseMoment.evaluate, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply Finset.sum_nonneg
  intro i hi
  have h₁ := h i ((Polynomial.le_natDegree_of_mem_supp i hi).trans (degree n m))
  simp only [Int.coe_castRingHom]
  exact mul_nonneg (by exact_mod_cast h₁) (pow_nonneg ht _)

theorem single_of_coefficients
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ K : ℕ, ∃ n ≥ K, ∃ k ≥ K, Pass n (k*n)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_pairs hp
  intro t ht _ K
  obtain ⟨n,hn,k,hk,h⟩ := h K
  exact ⟨n,hn,k,hk,pass_nonneg h ht.le⟩

theorem single_of_square
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ K : ℕ, ∃ n ≥ K, Pass n (n*n)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_coefficients hp
  intro K
  obtain ⟨n,hn,h⟩ := h K
  exact ⟨n,hn,n,hn,h⟩

theorem negative_coefficient
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ K : ℕ, ∀ n ≥ K, ∀ k ≥ K, ∃ i ≤ 2*(k*n), (form n (k*n)).coeff i < 0 := by
  have hf : ¬ ∀ K : ℕ, ∃ n ≥ K, ∃ k ≥ K, Pass n (k*n) :=
    fun H => h (single_of_coefficients hp H)
  unfold Pass at hf
  push Not at hf
  exact hf

end
end Theory.KitaevCut.Walk
