import SurfaceSizes
import InsetWaveResult

/-! # Uniform finite-ring bound at 100000/212943 and at the first zero -/

set_option autoImplicit false
namespace Theory.KitaevBlock.Surface
open UnsolvedTargets.Kitaev KitaevLimit Set KitaevCut.Inset.WindowCertified

theorem at_point {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {E : ℝ} (hE : ground N (100000/212943) E) :
    0 < E ∧ E ≤ (100000/212943:ℝ)^2 ∧ E / N ≤ (100000/212943:ℝ)^2 / N :=
  restored_bound (by norm_num) density_zero hN hE

theorem least_zero_bound {p : ℝ}
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    {N : ℕ} [NeZero N] (hN : 3 ≤ N) {E : ℝ} (hE : ground N p E) :
    0 < E ∧ E ≤ p^2 ∧ E < 0.220533 ∧ E / N ≤ p^2 / N := by
  have hpos : 0 < p := by
    apply lt_of_le_of_ne hp.1.1.1
    intro hz
    have h := hp.1.2
    rw [← hz,density_origin] at h
    norm_num at h
  have hx := (first_zero_bound hp).1
  obtain ⟨h1,h2,h3⟩ := restored_bound ⟨hpos,hx.trans_lt (by norm_num)⟩ hp.1.2 hN hE
  exact ⟨h1,h2,h2.trans_lt ((pow_le_pow_left₀ hpos.le hx 2).trans_lt (by norm_num)),h3⟩

theorem from_503 {N : ℕ} [NeZero N] (hN : 503 ≤ N)
    {E : ℝ} (hE : ground N (100000/212943) E) :
    0 < E ∧ E < 0.220533 ∧ 0 < E / N ∧ E / N < 0.000438436 :=
  near_046961 (by norm_num) density_zero le_rfl hN hE

end Theory.KitaevBlock.Surface
