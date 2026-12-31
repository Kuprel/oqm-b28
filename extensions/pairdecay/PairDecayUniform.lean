import PairDecayArea

/-!
# The two estimates have the same geometric rate
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PairDecay
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {U V : Matrix ι ι ℂ} {u : ι → ℝ} {x y : ι → ℂ}
    {A B R M L δ f g : ℝ} {l : ℕ} {o : ι}

variable {v w : ℕ → ι → ℂ}

theorem simultaneous (hp : P *ᵥ u = u) (hu : ∀ i, 0 < u i)
    (ho : ∀ᶠ l : ℕ in atTop, ∀ i, 0 < (P^l) i o)
    (hA : 0 < A) (hδ : 0 < δ) (hL : 0 < L) :
    ∃ c R B : ℝ, 0 < c ∧ 0 < R ∧ 0 < B ∧
      ∀ g : ℝ, 0 ≤ g → g ≤ L → 1/2 ≤ 1-c*g ∧ 1-c*g ≤ 1 ∧
      ∀ (U V : Matrix ι ι ℂ) (v w : ℕ → ι → ℂ),
      Controls P U → Controls P V → ‖U o o‖ + δ*g ≤ P o o →
      Dom u A (v 0) → w 0 = 0 →
      (∀ k, v (k+1) = U *ᵥ v k) → (∀ k, w (k+1) = U *ᵥ w k + V *ᵥ v k) →
      ∀ k, Dom u (R*(1-c*g)^k) (v k) ∧ Area u (B*(1-c*g)^k) (v k) (w k) := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 ho
  obtain ⟨M,hM,hm⟩ := spread hu (hl l le_rfl)
  obtain ⟨D,hD,hd⟩ := spread hu (hl (l+1) (Nat.le_succ l))
  obtain ⟨c,hc,h⟩ := choose_rate hM hδ hD l hL
  let R := 2^(l+1)*A
  have hR : 0 < R := by unfold R; positivity
  refine ⟨c,R,reserve (l+1) R D,hc,hR,reserve_pos (Nat.succ_pos _) hR D,
    fun g hg hg' => ?_⟩
  obtain ⟨hr,hr',h1,h2⟩ := h g hg hg'
  refine ⟨hr,hr',fun U V v w hU hV h0 hv₀ hw₀ hv hw k => ?_⟩
  have ht := decay_v hU hp hv hv₀ hA.le hu h0 (mul_nonneg hδ.le hg) hm hr h1
  exact ⟨ht k,decay_area hU hp hV hu hv hw hw₀ ht hR hr hr'
    (Nat.succ_pos _) hD hd h2 k⟩

end
end Theory.KitaevCut.PairDecay
