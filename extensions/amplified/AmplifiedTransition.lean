import AmplifiedHarmonic

/-!
# A comparison allowing polynomial growth

For the equivalent condition the successes may lie in any set
of lengths with divergent sum of reciprocals. A simpler sufficient
condition permits a factor linear in the length after taking powers.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Amplified
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}
open Descent Propagation

theorem nearby_failure
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hd : 0 < d) :
    ∃ a b : ℝ, rootLimit < a ∧ a < b ∧ b ≤ lastLimit ∧ b-a < d ∧
      0 < bulk a ∧ bulk b = 0 := by
  obtain ⟨t,ht,hu⟩ := positive_interior hp fail
  obtain ⟨a,b,ha,hab,hb,hg,he,hz⟩ := near_zero ht.1 ht.2 hu hd
  have ha' := rootLimit_mem.1.trans_lt (ht.1.trans_le ha)
  have hb' := ha'.trans hab
  exact ⟨a,b,ht.1.trans_le ha,hab,hb,hg, (nonnegative ha').lt_of_ne
    (fun h => he.ne' ((limit_zero_iff ha').mpr h.symm)), (limit_zero_iff hb').mp hz⟩

theorem harmonic_obstruction
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hd : 0 < d) :
    ∃ a b x : ℝ, rootLimit < a ∧ a < b ∧ b ≤ lastLimit ∧ b-a < d ∧
      0 < x ∧ ∀ K : ℝ, 0 ≤ K → Summable (accepted a b K x) := by
  obtain ⟨a,b,ha,hab,hb,hg,h1,h2⟩ := nearby_failure hp fail hd
  have h := rootLimit_mem.1.trans_lt ha
  obtain ⟨x,hx,hk⟩ := finite_weight h (h.trans hab) h1 h2
  exact ⟨a,b,x,ha,hab,hb,hg,hx,hk⟩

theorem single_iff_harmonic
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hd : 0 < d) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔
      ∀ a b : ℝ, rootLimit < a → a < b → b ≤ lastLimit → b-a < d →
        ∀ x : ℝ, 0 < x → ∃ K : ℝ, 0 ≤ K ∧ ¬ Summable (accepted a b K x) := by
  constructor
  · intro h a b ha hab hb _ x hx
    have ht := rootLimit_mem.1.trans_lt ha
    have hz := (limit_zero_iff ht).mp (limit_interior hp h ht (hab.le.trans hb))
    exact ⟨0,le_rfl,infinite_weight ht hz b hx⟩
  · intro h
    by_contra fail
    obtain ⟨a,b,x,ha,hab,hb,hg,hx,hk⟩ := harmonic_obstruction hp fail hd
    obtain ⟨K,hK,h'⟩ := h a b ha hab hb hg x hx
    exact h' (hk K hK)

theorem single_of_polynomial_comparison
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hd : 0 < d)
    (h : ∀ a b : ℝ, rootLimit < a → a < b → b ≤ lastLimit → b-a < d →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
        (1 - susceptibility a n) ^ degree b ≤
          K * ((n:ℝ)+1) * (1 - susceptibility b n) ^ degree b) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply (single_iff_harmonic hp hd).mpr
  intro a b ha hab hb hg x hx
  obtain ⟨K,hK,he⟩ := h a b ha hab hb hg
  refine ⟨K,hK,divergent_of_eventual ?_⟩
  filter_upwards [he] with n hn
  simp only [susceptibility_eq,sub_sub_cancel] at hn
  rw [accepted,ite_eq_left]
  exact hn.trans (le_add_of_nonneg_left hx.le)

end
end Theory.KitaevCut.Amplified
