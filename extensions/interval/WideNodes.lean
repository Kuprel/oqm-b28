import WideRange
import W064Good
import W062Good
import N064Good
import N062Good

/-! The two pairs cover the new interval, including both endpoints. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevCut.Wide
open Cert

variable {e : ℝ}

theorem energy (lo : 31/500 ≤ e) (hi : e ≤ 8/125) : HeldW e E₀ w₁ w₂ d₀ := by
  have a := NodeW.of W064_good (by decide +kernel)
  have b := NodeW.of W062_good (by decide +kernel)
  have ab : PairW W064.wideNum W062.wideNum := by decide +kernel
  apply NodeW.between a b ab (by linarith)
  · rw [show W062.wideNum.e = 31/500 by decide +kernel]
    push_cast
    exact lo
  · rw [show W064.wideNum.e = 8/125 by decide +kernel]
    push_cast
    exact hi

theorem noise (he : 0 < e) (lo : 31/500 ≤ e) (hi : e ≤ 8/125) : HeldN e he := by
  have a := NodeN.of N064_good (by decide +kernel) (by decide +kernel)
  have b := NodeN.of N062_good (by decide +kernel) (by decide +kernel)
  have ab : PairN N064.wideNum N062.wideNum := by decide +kernel
  apply NodeN.between a b ab he
  · rw [show N062.wideNum.e = 31/500 by decide +kernel]
    push_cast
    exact lo
  · rw [show N064.wideNum.e = 8/125 by decide +kernel]
    push_cast
    exact hi

end Theory.KitaevCut.Wide
