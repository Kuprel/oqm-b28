import FarSignRemote

/-!
# A sufficient condition on individual signed flips
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.FarSign
open Matrix Finset Set Filter KitaevLimit LogRatio Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem escape (ha : 2 ≤ a) (M : ℕ) :
    ∀ᶠ n in atTop, ∀ i, distant a n i → M ≤ i := by
  obtain ⟨j,hj⟩ := exists_nat_gt (a^M)
  refine (eventually_ge_atTop j).mono fun n h i hi => ?_
  by_contra! he
  have hg := pow_le_pow_right₀ (by linarith : 1 ≤ a) (show i+1 ≤ M from he)
  unfold distant at hi
  linarith only [hg,hi,hj, Nat.cast_le (α := ℝ) |>.mpr h]

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem escape_sign (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0)
    (M : ℕ) (hK : 0 ≤ K) :
    ∃ᶠ n in atTop, bad (fun _ i => M ≤ i) n K := by
  obtain ⟨a,ha,he⟩ := return_has_far hp hfail
  by_contra hf
  refine large_of_cofinal _ ?_ (he K hK)
  filter_upwards [escape ha M,not_frequently.mp hf] with n hn hg
  exact fun h => hg (bad_mono h (fun i _ => hn i))

theorem single_of_sites (M : ℕ) (hK : 0 ≤ K)
    (test : ∀ᶠ n in atTop, ∀ t r : ℝ, 0 < t → t < r → r ≤ 1 →
      t ∈ Ioo (firstRoot n) (lastRoot n) → r ∈ Ioo (firstRoot (n+1)) (lastRoot (n+1)) →
      ∀ (u : Cube n → ℝ) (v : Cube (n+1) → ℝ),
      Good (D t n) u 0 → Good (D r (n+1)) v 0 →
      u ⬝ᵥ (direction n *ᵥ u) ≤ 0 → v ⬝ᵥ (direction (n+1) *ᵥ v) ≤ 0 →
      severe n (K+2) t r u v →
      ∀ i ≤ n, M ≤ i → -summand i u v ≤ K * (u ⬝ᵥ added v)) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra hf
  obtain ⟨n,⟨t,r,u,v,ht,htr,hr,h₁,h₂,hu,hv,ku,kv,he,i,hi,hM,hf⟩,hs⟩ :=
    ((escape_sign hp hf M hK).and_eventually test).exists
  exact hf.not_ge (hs t r ht htr hr h₁ h₂ u v hu hv ku kv he i hi hM)

end
end Theory.KitaevCut.FarSign
