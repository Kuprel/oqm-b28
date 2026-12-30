import InsetWaveResult
import RiseTotal

/-!
# Both endpoints of the bracket for the least zero
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.StrictPoint
open KitaevLimit Set

theorem bracket :
    ∃ p : ℝ, IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p ∧
      0.460135 < p ∧ p ≤ 50000/106383 ∧ (50000/106383:ℝ) < 0.47 ∧ p < 0.47 ∧
      ∀ a : ℝ, 0 ≤ a → a < p → 0 < densityE a := by
  obtain ⟨p,hp,ha,hb,hc,hd⟩ := below_047
  exact ⟨p,hp,SpinRise.covered.zero_gt hp.1.1.1 hp.1.2,ha,by norm_num,
    hc.trans_le (by norm_num),hd⟩

end Theory.KitaevCut.Inset.StrictPoint
