import OddsWidth

/-!
# Single restoration is equivalent to sublinear separation in integer rows
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

theorem eventually_narrow (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (hB : 0 < m) :
    ∀ᶠ n in atTop, ∀ᶠ k in atTop, Narrow m n k := by
  have hh := amplitude_limit
  rw [(single_iff_limits hp).mp h,sub_self] at hh
  have he := hh.eventually (Iio_mem_nhds (show (0:ℝ) < 1/(m:ℝ) by positivity))
  rw [sizes,eventually_curry_iff] at he
  filter_upwards [he] with n hn
  filter_upwards [hn,eventually_gt_atTop 0] with k hk hk'
  exact (narrow hk' hB).mpr hk

theorem eventually_wide (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, ∀ᶠ k in atTop, ¬ Narrow m n k := by
  have hr := rootLimit_le_lastLimit.lt_of_ne (mt (single_iff_limits hp).mpr h)
  have hq := sub_pos.mpr (Zoom.rate_mono rootLimit_mem.1 hr)
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(Zoom.rate lastLimit-Zoom.rate rootLimit))
  have hu : 0 < m := Nat.cast_pos.mp ((div_pos one_pos hq).trans hm)
  have he : 1/(m:ℝ) < Zoom.rate lastLimit-Zoom.rate rootLimit := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hq,mul_comm] at hm
    exact hm
  have hw := amplitude_limit.eventually (Ioi_mem_nhds he)
  rw [sizes,eventually_curry_iff] at hw
  refine ⟨m,hu,?_⟩
  filter_upwards [hw] with n hn
  filter_upwards [hn,eventually_gt_atTop 0] with k hk hk'
  rw [narrow hk' hu]
  exact not_lt_of_ge (le_of_lt hk)

theorem single_iff (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔
      ∀ m : ℕ, 0 < m → ∃ᶠ n in atTop, ∃ᶠ k in atTop, Narrow m n k := by
  constructor
  · intro h m hm
    exact ((eventually_narrow hp h hm).mono (fun _ hn => hn.frequently)).frequently
  intro h
  by_contra hz
  obtain ⟨m,hm,h'⟩ := eventually_wide hp hz
  obtain ⟨n,hn,hn'⟩ := ((h m hm).and_eventually h').exists
  exact hn hn'

end
end Theory.KitaevCut.Odds
