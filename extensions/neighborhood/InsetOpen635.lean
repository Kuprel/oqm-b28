import InsetLocalRing
import InsetWaveResult

/-!
# A neighborhood of 50000/106383 has zero limiting energy density
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
namespace Theory.KitaevCut.Inset.StrictPoint
open Set Machine Machine.Iron Machine.Iron.Fields KitaevLimit Galerkin Neighborhood
open Filter Topology
noncomputable section

theorem Displays.solutions_near (h : Displays) :
    ∀ᶠ t : ℝ in 𝓝 0, HasSolution (12766/100000 + t) := by
  refine Neighborhood.around (M := Guard.Strict.machine)
    (A := cfg0.model.action 1.01175) (U := cfg0.model.right 1.01175)
    (H := cfg1.model.action 1.0125) (V := cfg1.model.right 1.0125)
    budget Guard.Strict.seeded StrictStorage.tested.wider ?_ ?_ Setting.high_odd ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Guard.Strict.series]
    exact known0.endpoint tests0 Setting.low_link (by norm_num [StrictPoint.low])
      (by norm_num) h.low StrictGain.at_lower
  · rw [Guard.Strict.series]
    exact known1.endpoint tests1 Setting.high_link (by norm_num [StrictPoint.high])
      (by norm_num) h.high StrictGain.at_upper
  · exact model_pair known0.complete known0.opposite (by norm_num)
  · exact model_pair known1.complete known1.opposite (by norm_num)
  · norm_num
  · norm_num [Neighborhood.Strict,StrictPoint.low,Row.cost,Row.mu]
  · norm_num [Neighborhood.Strict,StrictPoint.high,Row.cost,Row.mu]
  · norm_num

theorem neighborhood_zero :
    ∀ᶠ α : ℝ in 𝓝 (50000/106383 : ℝ), α ∈ Ioo (0:ℝ) (1/2) ∧ densityE α = 0 :=
  density_near (by norm_num) (by norm_num) (by norm_num) Rotor.realization.solutions_near

theorem window_zero :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Icc (50000/106383-δ) (50000/106383+δ),
      α ∈ Ioo (0:ℝ) (1/2) ∧ densityE α = 0 :=
  interval_zero neighborhood_zero

theorem first_strict {p : ℝ}
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) :
    p < 50000/106383 := strict_first hp neighborhood_zero

theorem root_strict : 12766/100000 < lastLimit :=
  strict_limit (by norm_num) Rotor.realization.solutions_near

open UnsolvedTargets.Kitaev

theorem open_interval :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (50000/106383-δ) (50000/106383+δ),
      x ∈ Ioo (0:ℝ) (1/2) ∧ RingZero x ∧
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ E, ground n x E → 0 < E ∧ E < 0.33135 :=
  energy_interval (by norm_num) neighborhood_zero

theorem strict_ring :
    ∃ p : ℝ, IsLeast {x : ℝ | x ∈ Icc 0 (1/2 : ℝ) ∧ RingZero x} p ∧ p < 50000/106383 ∧
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ E, ground n p E → 0 < E ∧ E < 0.33135 :=
  strict_quantitative (by norm_num) neighborhood_zero

theorem all_rings (N : ℕ) [NeZero N] (hN : 3 ≤ N) {E : ℝ}
    (hE : ground N (50000/106383) E) : 0 < E ∧ E < 0.33135 :=
  finite_ceiling hN (by norm_num) density_zero (by norm_num) hE

theorem sites_from_503 (N : ℕ) [NeZero N] (hN : 503 ≤ N) {E : ℝ}
    (hE : ground N (50000/106383) E) :
    0 < E ∧ E < 0.33135 ∧ E / N < 0.000659 := by
  obtain ⟨hp,hb⟩ := all_rings N (by omega) hE
  have h : (503 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact ⟨hp,hb,(div_lt_iff₀ (by linarith : 0 < (N:ℝ))).mpr (by linarith)⟩

end
end Theory.KitaevCut.Inset.StrictPoint
