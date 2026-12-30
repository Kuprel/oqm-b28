import RelativeWindow

/-!
# Trials that allow a loss proportional to their own cost
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Relative
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {a b r s t c d p K x y z k : ℝ}

def Allows (n : ℕ) (t r K : ℝ) : Prop :=
  ∃ u : Cube n → ℝ, u ⬝ᵥ u = 1 ∧ cost t u ≤ level t n + r ∧
    -r ≤ response t u + 2*K*cost t u

def Checks (K : ℝ) : Prop :=
  ∀ t : ℚ, 0 < (t:ℝ) → ∀ r : ℝ, 0 < r → ∀ N : ℕ, ∃ n ≥ N,
    (t:ℝ) ≤ firstRoot n ∨ lastRoot n ≤ (t:ℝ) ∨ Allows n t r K

theorem single_iff_checks
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hK : 0 ≤ K) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔ Checks K := by
  constructor
  · intro h t ht r hr N
    obtain ⟨n,hn,hj⟩ := (single_iff_tests hp).mp h t ht r hr N
    refine ⟨n,hn,?_⟩
    rcases hj with he|he|⟨u,hu,hc,hs⟩
    · exact .inl he
    · exact .inr (.inl he)
    · have nn : 0 ≤ cost t u := div_nonneg (dot_self_nonneg _) (by positivity)
      exact .inr (.inr ⟨u,hu,hc,hs.trans (le_add_of_nonneg_right (by positivity))⟩)
  · intro tests
    by_contra h
    obtain ⟨b,c,r,hb,hbc,_,hr,he⟩ := interval hp h hK
    obtain ⟨t,ht,ht'⟩ := exists_rat_btwn hbc
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    obtain ⟨n,hn,hh⟩ := tests t ((rootLimit_mem.1.trans_lt hb).trans ht) r hr N
    obtain ⟨hf,hl,neg⟩ := hN n hn
    rcases hh with hf'|hl'|⟨u,hu,hc,hs⟩
    · exact (hf.trans ht).not_ge hf'
    · exact (ht'.trans hl).not_ge hl'
    linarith only [hs,hr,neg t ⟨ht.le,ht'.le⟩ u hu hc]

theorem shifted_cost (u : Cube n → ℝ) (t d : ℝ) :
    ((arm t n *ᵥ u) ⬝ᵥ (arm (t+d) n *ᵥ u)) / ((n:ℝ)+1) =
      cost t u + d/2 * response t u := by
  have e : arm (t+d) n = arm t n + d • direction n := by
    rw [arm,arm,affine (t+d) t,show t+d-t = d by ring]
    abel
  rw [e,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul,Descent.cost,q,response]
  ring

/-- A single fixed positive shift suffices in the mixed trial test. -/
theorem single_of_shift
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hd : 0 < d)
    (h : ∀ t : ℚ, 0 < (t:ℝ) → ∀ r : ℝ, 0 < r → ∀ N : ℕ, ∃ n ≥ N,
      firstRoot n < t → (t:ℝ) < lastRoot n → ∃ u : Cube n → ℝ, u ⬝ᵥ u = 1 ∧
        cost t u ≤ level t n + r ∧ 0 ≤ (arm t n *ᵥ u) ⬝ᵥ (arm (t+d) n *ᵥ u)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply (single_iff_checks hp (show 0 ≤ 1/d by positivity)).mpr
  intro t ht r hr N
  obtain ⟨n,hn,hj⟩ := h t ht r hr N
  refine ⟨n,hn,?_⟩
  rcases le_or_gt (t:ℝ) (firstRoot n) with h₁|h₁
  · exact .inl h₁
  rcases le_or_gt (lastRoot n) (t:ℝ) with h₂|h₂
  · exact .inr (.inl h₂)
  obtain ⟨u,hu,hc,hs⟩ := hj h₁ h₂
  refine .inr (.inr ⟨u,hu,hc,?_⟩)
  have a := div_nonneg hs (show (0:ℝ) ≤ n+1 by positivity)
  rw [shifted_cost] at a
  apply le_trans (neg_nonpos.mpr hr.le)
  field_simp
  linarith only [a]

end
end Theory.KitaevCut.Relative
