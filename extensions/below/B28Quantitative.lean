import InsetWaveResult
import Kitaev.FiniteEnergy
import Kitaev.SpinEstimate

/-!
# B28 in terms of the periodic ground energies

The rational is a zero of the limiting density. Each individual ring
has strictly positive total ground energy at this same coupling.
-/
set_option autoImplicit false
namespace Theory.B28
open Set KitaevLimit KitaevCut.Inset.StrictPoint
open Filter UnsolvedTargets.Kitaev
open scoped Topology

/-- The limit concerns the ground energy of the periodic Majorana Hamiltonian
on every ring of size at least three. -/
theorem ring_at_point (E : ℕ → ℝ)
    (hE : ∀ n, ground (n+3) (50000/106383) (E n)) :
    Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0) := by
  simpa only [density_zero] using ground_limit (by norm_num) hE

theorem ring_zero_iff {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) :
    densityE α = 0 ↔ ∃ E : ℕ → ℝ, (∀ n, ground (n+3) α (E n)) ∧
      Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro h
    exact ⟨ringE α,ring_ground α,by simpa only [h] using ring_limit ha⟩
  · rintro ⟨E,hE,he⟩
    exact tendsto_nhds_unique (ground_limit ha hE) he

/-- The quantitative target in B28, with the zero set written directly in
terms of the periodic ground energies. No assumption about connectedness
or a transition point appears in the hypotheses. -/
theorem quantitative :
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧
        ∃ E : ℕ → ℝ, (∀ n, ground (n+3) α (E n)) ∧
          Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0)} p ∧
      p ≤ 50000/106383 ∧ p < 0.47 := by
  obtain ⟨p,hp,ha,_,hc,_⟩ := below_047
  refine ⟨p,⟨⟨hp.1.1,(ring_zero_iff hp.1.1).mp hp.1.2⟩,?_⟩,
    ha,hc.trans_le (by norm_num)⟩
  intro a h
  exact hp.2 ⟨h.1,(ring_zero_iff h.1).mpr h.2⟩


theorem finite_ring (n : ℕ) {E : ℝ} (hE : ground (n+3) (50000/106383) E) :
    0 < E ∧ E < 0.665 := by
  refine ⟨KitaevPauli.Ring.energy_pos (by omega) (by norm_num) hE, ?_⟩
  rw [KitaevBound.ground_unique hE (ring_ground _ _)]
  have h := KitaevPauli.ring_error (α := 50000/106383) (by norm_num) n
  rw [density_zero, mul_zero, sub_zero] at h
  have hs : Real.sqrt 2 ≤ 1.4143 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith [(le_abs_self _).trans h]

end Theory.B28
