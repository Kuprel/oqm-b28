import ExcursionMinors

/-!
# A comparison of two rows of integers suffices

The two unbounded quantifiers are nested. No rate of convergence uniform
in the length is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Excursions
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def Pass (n i : ℕ) : Prop := Ordered (top n i) (bottom n i)

theorem antitone_ratio (h : Pass n i) (ha : 0 < a) (hab : a < b) :
    ratio b n i ≤ ratio a n i := by
  have hm := compare ha hab h
  rw [eval_top,eval_top,eval_bottom,eval_bottom] at hm
  exact (div_le_div_iff₀ (denominator_pos (ha.trans hab) n i)
    (denominator_pos ha n i)).mpr hm

theorem antitone_derivative (h : ∀ K : ℕ, ∃ i ≥ K, Pass n i) (ha : 0 < a)
    (hab : a < b) : susceptibility b n ≤ susceptibility a n := by
  apply derivative_comparison ha hab
  intro K
  obtain ⟨i,hi,h⟩ := h K
  exact ⟨i,hi,antitone_ratio h ha hab⟩

theorem single_of_minors
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ N : ℕ, ∃ n ≥ N, ∀ K : ℕ, ∃ i ≥ K, Pass n i) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_antitone hp
  intro a b ha hab N
  obtain ⟨n,hn,h⟩ := h N
  exact ⟨n,hn,antitone_derivative h ha hab⟩

theorem negative_minor
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ, ∀ m ≥ K,
      ∃ i j : ℕ, i < j ∧ j ≤ max (top n m).natDegree (bottom n m).natDegree ∧
        (top n m).coeff i * (bottom n m).coeff j <
        (top n m).coeff j * (bottom n m).coeff i := by
  have h : ¬ ∀ N : ℕ, ∃ n ≥ N, ∀ K : ℕ, ∃ i ≥ K, Pass n i :=
    fun hh => fail (single_of_minors hp hh)
  unfold Pass Ordered at h
  push Not at h
  exact h

end
end Theory.KitaevCut.Excursions
