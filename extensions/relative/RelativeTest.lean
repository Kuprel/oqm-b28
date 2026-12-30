import RelativeGround

/-!
# A test restricted to a band of signed values
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Relative
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {a b r s t c d p K x y z k : ℝ}

def Band (n : ℕ) (K s : ℝ) : Prop :=
  1 ≤ s ∧ K*s < √((n:ℝ)+1)

def Condition (K : ℝ) : Prop :=
  ∀ t : ℚ, 0 < (t:ℝ) → ∀ N : ℕ, ∃ n ≥ N, firstRoot n < t → (t:ℝ) < lastRoot n →
    ∀ (u : Cube n → ℝ) (s : ℝ), Good (arm t n) u s → Band n K s →
      -K*s ≤ u ⬝ᵥ (direction n *ᵥ u)

theorem band_window
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (hK : 0 ≤ K) :
    ∃ b c : ℝ, rootLimit < b ∧ b < c ∧ c < lastLimit ∧
      ∀ᶠ n in atTop, firstRoot n < b ∧ c < lastRoot n ∧
        ∀ t ∈ Icc b c, ∀ (u : Cube n → ℝ) (s : ℝ), Good (arm t n) u s →
          Band n K s ∧ u ⬝ᵥ (direction n *ᵥ u) < -K*s := by
  obtain ⟨b,c,r,hb,hbc,hc,hr,he⟩ := ground_window hp fail hK
  have hh : Tendsto (fun n : ℕ => √((n:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun n : ℕ =>
      show (n:ℝ) ≤ n+1 by linarith) tendsto_natCast_atTop_atTop)
  refine ⟨b,c,hb,hbc,hc,?_⟩
  filter_upwards [he,hh.eventually (eventually_gt_atTop (1/r))] with j hj hj'
  refine ⟨hj.1,hj.2.1,fun t ht u s hu => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hj.2.2 t ht u s hu
  have h₄ := (div_lt_iff₀ hr).mp hj'
  exact ⟨⟨by linarith only [h₁,h₄],h₂⟩,by linarith only [h₃,h₄]⟩

theorem single_iff_condition
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hK : 0 ≤ K) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔ Condition K := by
  constructor
  · intro h t ht N
    rcases le_or_gt (t:ℝ) lastLimit with h₁|h₁
    · have hz := (limit_zero_iff ht).mp (limit_interior hp h ht h₁)
      refine ⟨N,le_rfl,fun _ _ u s hu hs => ?_⟩
      have bound := (signal_test ht).mp hz N
      rw [mul_assoc,← signed_signal ht hu] at bound
      have h₂ : 1 ≤ √2 := by norm_num
      exact False.elim (bound.not_ge (one_le_mul_of_one_le_of_one_le h₂ hs.1))
    · obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop N).and
        (lastRoot_tendsto.eventually (Iio_mem_nhds h₁))).exists
      exact ⟨n,hn,fun _ hb => False.elim (hb.not_ge (le_of_lt hl))⟩
  · intro test
    by_contra fail
    obtain ⟨b,c,hb,hbc,_,he⟩ := band_window hp fail hK
    obtain ⟨t,ht,ht'⟩ := exists_rat_btwn hbc
    have ht₀ := (rootLimit_mem.1.trans_lt hb).trans ht
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    obtain ⟨n,hn,hj⟩ := test t ht₀ N
    obtain ⟨hf,hl,neg⟩ := hN n hn
    obtain ⟨u,s,hu⟩ := exists_arm ht₀ n
    have hh := neg t ⟨ht.le,ht'.le⟩ u s hu
    exact hh.2.not_ge (hj (hf.trans ht) (ht'.trans hl) u s hu hh.1)

end
end Theory.KitaevCut.Relative
