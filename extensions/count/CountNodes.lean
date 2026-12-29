import CountRange
import W066Good
import W062Good
import N066Good
import N062Good

/-! The two pairs cover the new interval, including both endpoints. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevCut.Count
open Cert

variable {e : ℝ}

theorem energy (lo : 31/500 ≤ e) (hi : e ≤ 33/500) : HeldW e E₀ w₁ w₂ d₀ := by
  have a := NodeW.of W066_good (by decide +kernel)
  have b := NodeW.of W062_good (by decide +kernel)
  have ab : PairW W066.countNum W062.countNum := by decide +kernel
  apply NodeW.between a b ab (by linarith)
  · rw [show W062.countNum.e = 31/500 by decide +kernel]
    push_cast
    exact lo
  · rw [show W066.countNum.e = 33/500 by decide +kernel]
    push_cast
    exact hi

theorem noise (he : 0 < e) (lo : 31/500 ≤ e) (hi : e ≤ 33/500) : HeldN e he := by
  have a := NodeN.of N066_good (by decide +kernel) (by decide +kernel)
  have b := NodeN.of N062_good (by decide +kernel) (by decide +kernel)
  have ab : PairN N066.countNum N062.countNum := by decide +kernel
  apply NodeN.between a b ab he
  · rw [show N062.countNum.e = 31/500 by decide +kernel]
    push_cast
    exact lo
  · rw [show N066.countNum.e = 33/500 by decide +kernel]
    push_cast
    exact hi

end Theory.KitaevCut.Count
