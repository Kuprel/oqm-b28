import FallWindow

/-!
# The finite test for a single transition
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Descent
open Splice _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
variable {a b x y z k p : ℝ}

def Trial (n : ℕ) (t r : ℝ) : Prop :=
  ∃ u : Cube n → ℝ, u ⬝ᵥ u = 1 ∧ cost t u ≤ level t n + r ∧ -r ≤ response t u

def Tests : Prop :=
  ∀ t : ℚ, 0 < (t:ℝ) → ∀ r : ℝ, 0 < r → ∀ N : ℕ, ∃ n ≥ N,
    (t:ℝ) ≤ firstRoot n ∨ lastRoot n ≤ (t:ℝ) ∨ Trial n t r

theorem negative_window
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ b c k r : ℝ, rootLimit < b ∧ b < c ∧ c < lastLimit ∧ 0 < k ∧ 0 < r ∧
      ∀ᶠ n in atTop, firstRoot n < b ∧ c < lastRoot n ∧
        ∀ z ∈ Icc b c, ∀ u : Cube n → ℝ, u ⬝ᵥ u = 1 →
          cost z u ≤ level z n + r → response z u ≤ -2*k := by
  obtain ⟨x,hx,hx'⟩ := positive_interior hp h
  have hx₀ := rootLimit_mem.1.trans_lt hx.1
  have hz := (limit_zero_iff (hx₀.trans hx.2)).mpr lastLimit_zero
  obtain ⟨k,a,b,hk,ha,hab,hb,hw,hd⟩ :=
    short_drop limit hx.2 (hz.trans_lt hx')
  have ha₀ := hx₀.trans_le ha
  have hb' : b < lastLimit := hb.lt_of_ne fun he =>
    (right_pos ha₀ hab hk hw hd).ne' (he.symm ▸ hz)
  let c := min (b+k) ((b+lastLimit)/2)
  have hbc : b < c := lt_min (by linarith) (by linarith)
  have hc : c < lastLimit := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hroot := (hx.1.trans_le ha).trans hab
  refine ⟨b,c,k,k*(b-a),hroot,hbc,hc,hk,mul_pos hk (sub_pos.mpr hab),?_⟩
  filter_upwards [persistent_drop ha₀ hab hk hd, firstRoot_tendsto.eventually
    (Iio_mem_nhds hroot)] with n hn hn'
  refine ⟨hn',hc.trans (lastLimit_lt n),fun z htz u hu hcu => ?_⟩
  exact negative_trial ha₀ hab hw hn ⟨htz.1,htz.2.trans (min_le_left _ _)⟩ hu hcu

theorem eventual_trial (ht : 0 < t) (hz : limit t = 0) (hr : 0 < r) :
    ∀ᶠ n in atTop, Trial n t r := by
  have hh := level_limit ht
  rw [hz] at hh
  filter_upwards [hh.eventually (Iio_mem_nhds (show 0 < r^2/4 by positivity))] with n hn
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  refine ⟨u,hu.unit,by rw [realized ht hu]; linarith,?_⟩
  have h := response_sq hu.unit t
  rw [realized ht hu] at h
  change level t n < r^2/4 at hn
  nlinarith

theorem single_iff_tests
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔ Tests := by
  constructor
  · intro h t ht r hr N
    rcases le_or_gt (t:ℝ) lastLimit with he|he
    · obtain ⟨n,hn,hu⟩ := ((eventually_ge_atTop N).and
        (eventual_trial ht (limit_interior hp h ht he) hr)).exists
      exact ⟨n,hn,.inr (.inr hu)⟩
    · obtain ⟨n,hn,hu⟩ := ((eventually_ge_atTop N).and
        (lastRoot_tendsto.eventually (Iio_mem_nhds he))).exists
      exact ⟨n,hn,.inr (.inl (le_of_lt hu))⟩
  · intro tests
    by_contra h
    obtain ⟨b,c,k,r,hb,hbc,_,hk,hr,he⟩ := negative_window hp h
    obtain ⟨t,ht,ht'⟩ := exists_rat_btwn hbc
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    obtain ⟨n,hn,hh⟩ := tests t ((rootLimit_mem.1.trans_lt hb).trans ht)
      (min r k) (lt_min hr hk) N
    obtain ⟨hf,hl,neg⟩ := hN n hn
    rcases hh with hf'|hl'|⟨u,hu,hc,hs⟩
    · exact (hf.trans ht).not_ge hf'
    · exact (ht'.trans hl).not_ge hl'
    have hh := neg t ⟨ht.le,ht'.le⟩ u hu
      (hc.trans (add_le_add_right (min_le_left _ _) _))
    linarith only [min_le_right r k,hs,hh,hk]

end
end Theory.KitaevCut.Descent
