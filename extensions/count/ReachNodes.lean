import ReachRange
import W068Good
import W066Good
import N068Good
import N066Good

/-! The two pairs cover the new interval, including both endpoints. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevCut.Count.Reach
open Cert

variable {e : ℝ}

theorem energy (lo : 33/500 ≤ e) (hi : e ≤ 17/250) : HeldW e E₀ w₁ w₂ d₀ := by
  have a := NodeW.of W068_good (by decide +kernel)
  have b := NodeW.of W066_good (by decide +kernel)
  have ab : PairW W068.reachNum W066.reachNum := by decide +kernel
  apply NodeW.between a b ab (by linarith)
  · rw [show W066.reachNum.e = 33/500 by decide +kernel]
    push_cast
    exact lo
  · rw [show W068.reachNum.e = 17/250 by decide +kernel]
    push_cast
    exact hi

theorem noise (he : 0 < e) (lo : 33/500 ≤ e) (hi : e ≤ 17/250) : HeldN e he := by
  have a := NodeN.of N068_good (by decide +kernel) (by decide +kernel)
  have b := NodeN.of N066_good (by decide +kernel) (by decide +kernel)
  have ab : PairN N068.reachNum N066.reachNum := by decide +kernel
  apply NodeN.between a b ab he
  · rw [show N066.reachNum.e = 33/500 by decide +kernel]
    push_cast
    exact lo
  · rw [show N068.reachNum.e = 17/250 by decide +kernel]
    push_cast
    exact hi

end Theory.KitaevCut.Count.Reach
