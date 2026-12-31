import TurnEnd

/-!
# Three finite tests for the periodic transition
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Turn
open Matrix Filter Set KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q₀ K x y z ε α β : ℝ}

def Pattern (n : ℕ) (K : ℝ) : Prop :=
  ∃ (t r : ℝ) (u : Cube n → ℝ) (v : Cube (n+1) → ℝ),
    0 < t ∧ t < r ∧ r ≤ 1 ∧
    t ∈ Ioo (firstRoot n) (lastRoot n) ∧ r ∈ Ioo (firstRoot (n+1)) (lastRoot (n+1)) ∧
    Good (D t n) u 0 ∧ Good (D r (n+1)) v 0 ∧
    u ⬝ᵥ (direction n *ᵥ u) ≤ 0 ∧ v ⬝ᵥ (direction (n+1) *ᵥ v) ≤ 0 ∧ severe n K t r u v

theorem Chain.pattern {z₀ : ℕ → ℝ} (h : Chain N b z₀) (hK : 0 ≤ K)
    {S : Set ℕ} (hS : ∀ n ∈ S, ¬ Pattern n K) : Summable (harmonic S) := by
  obtain ⟨u,hu⟩ := h.unit_vectors
  apply h.exceptional (fun j => (hu j).1) hK
  intro j hj hsevere
  exact hS _ hj ⟨z₀ j,z₀ (j+1),u j,u (j+1),(h.root j).1,h.grows j.lt_succ_self,h.bounded _,
    h.inside j,h.inside (j+1),(hu j).1,(hu (j+1)).1,(hu j).2,(hu (j+1)).2,hsevere⟩

theorem large_of_cofinal (S : Set ℕ) (hS : ∀ᶠ n in atTop, n ∈ S) :
    ¬ Summable (harmonic S) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hS
  intro hs
  have e : (fun j => harmonic S (j+N)) = fun j : ℕ => (1:ℝ) / ((N+j:ℕ)+1:ℝ) := by
    funext j
    rw [Nat.add_comm j N,harmonic,indicator_of_mem (hN (N+j) (Nat.le_add_right _ _))]
  have hh := (summable_nat_add_iff N).mpr hs
  rw [e] at hh
  exact not_summable_shift N hh

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem return_patterns (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) (hK : 0 ≤ K) :
    Summable (harmonic {n | ¬ Pattern n K}) := by
  obtain ⟨_,_,hc⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  exact hc.pattern hK (fun _ hn => hn)

theorem frequent_patterns (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) (hK : 0 ≤ K) :
    ∃ᶠ n in atTop, Pattern n K := by
  by_contra hn
  exact large_of_cofinal _ (not_frequently.mp hn) (return_patterns hp hfail hK)

theorem single_of_large_set {S : Set ℕ} (hS : ¬ Summable (harmonic S)) (hK : 0 ≤ K)
    (test : ∀ n ∈ S, ¬ Pattern n K) : ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply (single_iff_no_chain hp).mpr
  rintro ⟨_,_,h⟩
  exact hS (h.pattern hK test)

theorem single_of_root_direction
    (test : ∀ M : ℕ, ∃ n ≥ M, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
      ∀ u, Good (D t n) u 0 → 0 < u ⬝ᵥ (direction n *ᵥ u)) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply (single_iff_no_chain hp).mpr
  rintro ⟨k,z,h⟩
  obtain ⟨m,hm,ok⟩ := test k
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨u,hu,hl⟩ := (h.falls j).nonpositive
  exact hl.not_gt (ok _ (h.inside j) u hu)

end
end Theory.KitaevCut.Turn
