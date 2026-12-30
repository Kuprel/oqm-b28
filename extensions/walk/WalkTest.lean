import WalkPair

/-!
# A uniform consequence of a second transition

For one fixed integer k, a negative answer forces negative pairings
on an interval at every large length and every multiple of n at least kn.
-/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace Theory.KitaevCut.Walk
open Splice _root_.Theory.KitaevCut.Localization Descent Filter Matrix Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}

theorem error_small (hr : 0 < r) :
    ∃ K : ℕ, 0 < K ∧ ∀ k ≥ K, ∀ t ∈ Icc (0:ℝ) 1, height t / ((k:ℝ)+1) ≤ r := by
  obtain ⟨K,hK⟩ := exists_nat_gt (15/r)
  have hn : 0 < K := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 15/r) hK)
  refine ⟨K,hn,?_⟩
  intro k hk t ht
  have h : (K:ℝ) ≤ k := by exact_mod_cast hk
  have hp := (div_lt_iff₀ hr).mp (hK.trans_le h)
  rw [div_le_iff₀ (by positivity),height]
  nlinarith only [hp,hr,ht.1,ht.2]

theorem negative_pairs
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ b c : ℝ, 0 < b ∧ b < c ∧ c < 1 ∧
      ∃ K : ℕ, ∀ n ≥ K, ∀ k ≥ K, ∀ t ∈ Icc b c, pair t n (k*n) < 0 := by
  obtain ⟨b,c,z,r,hb,hbc,hc,hz,hr,he⟩ := negative_window hp h
  obtain ⟨K,hK,hk⟩ := error_small hr
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  have hb₀ := rootLimit_mem.1.trans_lt hb
  have hc₁ := hc.trans InverseMoment.last_lt_one
  refine ⟨b,c,hb₀,hbc,hc₁,max N K,?_⟩
  intro n hn k hkk t ht
  have h₁ : 0 < t := hb₀.trans_le ht.1
  have h₂ : t ≤ 1 := ht.2.trans hc₁.le
  have hk' := (le_max_right _ _).trans hkk
  have hn' := hK.trans_le ((le_max_right _ _).trans hn)
  have hv := (run_bound h₁ hn' (hK.trans_le hk')).1
  have hcost := (error_bound h₁ hn' (hK.trans_le hk')).trans
    (add_le_add_right (hk k hk' t ⟨h₁.le,h₂⟩) _)
  have hu := (hN n ((le_max_left _ _).trans hn)).2.2 t ht _ (unit hv) hcost
  rw [response_normal hv,response_pair] at hu
  apply lt_of_not_ge
  intro hpos
  exact (lt_of_le_of_lt (by positivity : (0:ℝ) ≤
    (run t n (k*n) ⬝ᵥ run t n (k*n))⁻¹ * (2 * (t * pair t n (k*n)) / ((n:ℝ)+1)))
    (hu.trans_lt (by linarith only [hz]))).false

theorem single_of_pairs
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ t : ℚ, 0 < (t:ℝ) → (t:ℝ) < 1 → ∀ K : ℕ,
      ∃ n ≥ K, ∃ k ≥ K, 0 ≤ pair t n (k*n)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra fail
  obtain ⟨b,c,hb,hbc,hc,K,hK⟩ := negative_pairs hp fail
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn hbc
  obtain ⟨n,hn,k,hk,hu⟩ := h t (hb.trans ht) (ht'.trans hc) K
  exact (hK n hn k hk t ⟨ht.le,ht'.le⟩).not_ge hu

theorem single_of_diagonal
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ t : ℚ, 0 < (t:ℝ) → (t:ℝ) < 1 → ∀ K : ℕ,
      ∃ n ≥ K, 0 ≤ pair t n (n*n)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_pairs hp
  intro t ht ht' K
  obtain ⟨n,hn,hu⟩ := h t ht ht' K
  exact ⟨n,hn,n,hn,hu⟩

end
end Theory.KitaevCut.Walk
