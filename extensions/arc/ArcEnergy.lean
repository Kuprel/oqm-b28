import ArcMix
import FrontNodes
import W078ArcGood
import W080ArcGood
import W082ArcGood

/-! Energy estimates on three adjacent intervals. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
namespace Theory.KitaevCut.Count.Arc
open Window Cert Front

variable {e : ℝ}

theorem energy (lo : 39/500 ≤ e) (hi : e ≤ 21/250) :
    Front.HeldW e Front.E₀ Front.w₁ Front.w₂ Front.d₀ := by
  have he : 0 < e := by linarith
  have m : (W080Arc.liftNum.e:ℝ) = 2/25 := by
    rw [show W080Arc.liftNum.e = 2/25 by decide +kernel]
    norm_num
  have k : (W082Arc.liftNum.e:ℝ) = 41/500 := by
    rw [show W082Arc.liftNum.e = 41/500 by decide +kernel]
    norm_num
  have a := Lift.NodeW.wide W080Arc_good (by decide +kernel)
  have b := Lift.NodeW.wide W082Arc_good (by decide +kernel)
  rcases le_total e (2/25) with t | t
  · apply betweenW a (Lift.NodeW.wide W078Arc_good (by decide +kernel))
      (by decide +kernel) he _ (by rwa [m])
    rw [show W078Arc.liftNum.e = 39/500 by decide +kernel]
    push_cast
    exact lo
  rcases le_total e (41/500) with s | s
  · exact betweenW b a (by decide +kernel) he (by rwa [m]) (by rwa [k])
  apply betweenW (Lift.NodeW.wide W084_good (by decide +kernel)) b
    (by decide +kernel) he (by rwa [k])
  rw [show W084.liftNum.e = 21/250 by decide +kernel]
  push_cast
  exact hi

end Theory.KitaevCut.Count.Arc
