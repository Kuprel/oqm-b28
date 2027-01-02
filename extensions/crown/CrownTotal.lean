import CrownRecords
import RiseTotal

/-! An unconditional height and integral bound after the first zero. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Trial.Crown
open KitaevLimit Set MeasureTheory

theorem from_zero {p : ℝ} (hp : p ∈ Icc 0 (1/2 : ℝ)) (hz : densityE p = 0) :
    Tile p (1/2) (13129711/10^13) (5304020719/(5*10^18)) :=
  records.after (SpinRise.covered.zero_gt hp.1 hz).le hp.2 hz

theorem first_zero :
    ∃ p : ℝ, IsLeast {x : ℝ | x ∈ Icc 0 (1/2:ℝ) ∧ densityE x = 0} p ∧
      0.460135 < p ∧ p ≤ 10/21 ∧
      (∀ x ∈ Icc p (1/2 : ℝ), densityE x < 1.313/10^6) ∧
      (∫ x in p..(1/2 : ℝ), densityE x) < 1.061/10^9 := by
  obtain ⟨_, _, _, p, hp, _, _, h, h', _⟩ := Count.Hundred.bracket
  have t := from_zero hp.1.1 hp.1.2
  exact ⟨p, hp, SpinRise.covered.zero_gt hp.1.1.1 hp.1.2, h.trans h',
    fun x hx => (t.height x hx).trans_lt (by norm_num), t.area.trans_lt (by norm_num)⟩

end Theory.KitaevCut.Trial.Crown

#audit_theorem Theory.KitaevCut.Trial.Crown.from_zero
#audit_theorem Theory.KitaevCut.Trial.Crown.first_zero
