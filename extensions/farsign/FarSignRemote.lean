import FarSignGap

/-!
# Negative signed flips far from the boundary
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.FarSign
open Matrix Finset Set Filter KitaevLimit LogRatio Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

/-- A violation, at a pair of increasing interior roots, at a site satisfying P. -/
def bad (P : ℕ → ℕ → Prop) (n : ℕ) (K : ℝ) : Prop :=
  ∃ (t r : ℝ) (u : Cube n → ℝ) (v : Cube (n+1) → ℝ),
    0 < t ∧ t < r ∧ r ≤ 1 ∧
    t ∈ Ioo (firstRoot n) (lastRoot n) ∧ r ∈ Ioo (firstRoot (n+1)) (lastRoot (n+1)) ∧
    Good (D t n) u 0 ∧ Good (D r (n+1)) v 0 ∧
    u ⬝ᵥ (direction n *ᵥ u) ≤ 0 ∧ v ⬝ᵥ (direction (n+1) *ᵥ v) ≤ 0 ∧
    severe n (K+2) t r u v ∧
    ∃ i ≤ n, P n i ∧ K * (u ⬝ᵥ added v) < -summand i u v

def distant (a : ℝ) (n i : ℕ) := (n:ℝ)+1 < a^(i+1)

theorem bad_mono {P Q : ℕ → ℕ → Prop} (h : bad P n K) (hle : ∀ i ≤ n, P n i → Q n i) :
    bad Q n K := by
  obtain ⟨t,r,u,v,ht,htr,hr,h₁,h₂,hu,hv,ku,kv,he,i,hi,hw,hf⟩ := h
  exact ⟨t,r,u,v,ht,htr,hr,h₁,h₂,hu,hv,ku,kv,he,i,hi,hle i hi hw,hf⟩

theorem chain_remote {f : ℕ → ℝ} (h : Chain N b f) :
    ∃ a : ℝ, 2 ≤ a ∧ ∀ K : ℝ, 0 ≤ K →
      Summable (Turn.harmonic {n | ¬ bad (distant a) n K}) := by
  have w (j : ℕ) := LogRatio.window (h.root 0).1
    (h.grows.monotone (Nat.zero_le j)) (h.bounded j)
  refine ⟨_, two_le (w 0).hz, ?_⟩
  intro K hK
  obtain ⟨u,hu⟩ := h.unit_vectors
  apply h.exceptional (fun j => (hu j).1) (show 0 ≤ K+2 by linarith)
  intro j hj he
  exact hj ⟨f j,f (j+1),u j,u (j+1),(h.root j).1,h.grows j.lt_succ_self,h.bounded _,
    h.inside j,h.inside (j+1),(hu j).1,(hu (j+1)).1,(hu j).2,(hu (j+1)).2,he,
    far_site (h.root j).1 (w (j+1)) hK (hu j).1 (hu (j+1)).1 he⟩

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem return_has_far (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∃ a : ℝ, 2 ≤ a ∧ ∀ K : ℝ, 0 ≤ K →
      Summable (Turn.harmonic {n | ¬ bad (distant a) n K}) := by
  obtain ⟨_,_,hc⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  exact chain_remote hc

theorem single_of_remote_test (test : ∀ a : ℝ, 2 ≤ a →
    ∃ (K : ℝ) (S : Set ℕ), 0 ≤ K ∧ ¬ Summable (Turn.harmonic S) ∧
    ∀ n ∈ S, ¬ bad (distant a) n K) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra hf
  obtain ⟨a,ha,he⟩ := return_has_far hp hf
  obtain ⟨K,S,hK,hS,hs⟩ := test a ha
  apply hS
  refine Summable.of_nonneg_of_le (harmonic_nonneg S) ?_ (he K hK)
  intro n
  by_cases hn : n ∈ S
  · rw [Turn.harmonic, Turn.harmonic, indicator_of_mem hn, indicator_of_mem (show n ∈ {m | ¬ bad (distant a) m K} from hs n hn)]
  · rw [Turn.harmonic, indicator_of_notMem hn]
    exact harmonic_nonneg _ n

end
end Theory.KitaevCut.FarSign
