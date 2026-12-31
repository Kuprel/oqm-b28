import CrossSizes
import InsetWaveResult

/-! # Uniform finite-ring bound at 100000/212943 and at the first zero -/

set_option autoImplicit false
namespace Theory.KitaevBlock.Interference
open UnsolvedTargets.Kitaev KitaevLimit Set KitaevCut.Inset.WindowCertified

theorem at_point {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    {E : ℝ} (hE : ground N (100000/212943) E) :
    0 < E ∧ E ≤ ceiling (100000/212943:ℝ) ∧ E < 0.152468363 :=
  total (t := 0.27326745) (by norm_num) density_zero le_rfl (by norm_num) (by norm_num)
    (by norm_num [numerator,cost]) hN hE

theorem least_zero_bound {p : ℝ}
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) {E : ℝ} (hE : ground N p E) :
    0 < E ∧ E ≤ ceiling p ∧ E < 0.152468363 := by
  have hpos : 0 < p := by
    apply lt_of_le_of_ne hp.1.1.1
    intro hz
    have h := hp.1.2
    rw [← hz,density_origin] at h
    norm_num at h
  have hx := (first_zero_bound hp).1
  exact total (t := 0.27326745) ⟨hpos,hx.trans_lt (by norm_num)⟩ hp.1.2 hx (by norm_num) (by norm_num)
    (by norm_num [numerator,cost]) hN hE

theorem from_503 {N : ℕ} [NeZero N] (hN : 503 ≤ N)
    {E : ℝ} (hE : ground N (100000/212943) E) :
    0 < E ∧ E < 0.152468363 ∧ 0 < E / N ∧ E / N < 0.000303118018 :=
  near_046961 (by norm_num) density_zero le_rfl hN hE

end Theory.KitaevBlock.Interference
