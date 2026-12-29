import PeakExtra
import FrontNodes
import W084PlusGood
import W090Good
import N090Good
import N090PlusGood
import G084Good
import G090Good

/-! Apply the four interpolation bounds with the same pair of rational endpoints. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1700000
namespace Theory.KitaevCut.Count.Peak
open Window Cert
open Band (Plus)
variable {e : ℝ}

theorem energy (lo : 21/250 ≤ e) (hi : e ≤ 9/100) : HeldW e E₀ w₁ w₂ d₀ := by
  refine betweenW (Lift.NodeW.wide W090_good (by decide +kernel))
    (Lift.NodeW.wide W084Plus_good (by decide +kernel)) (by decide +kernel)
    (by linarith) ?_ ?_
  · rw [show W084Plus.liftNum.e = 21/250 by decide +kernel]
    push_cast
    exact lo
  rw [show W090.liftNum.e = 9/100 by decide +kernel]
  push_cast
  exact hi

theorem gate (he : 0 < e) (lo : 21/250 ≤ e) (hi : e ≤ 9/100) : HeldGate e he := by
  have a := NodeG.of G090_good (by decide +kernel) (by decide +kernel)
  have b := NodeG.of G084_good (by decide +kernel) (by decide +kernel)
  have q : (G084.liftNum.e:ℝ) = 21/250 := by
    rw [show G084.liftNum.e = 21/250 by decide +kernel]
    push_cast
    rfl
  have r : (G090.liftNum.e:ℝ) = 9/100 := by
    rw [show G090.liftNum.e = 9/100 by decide +kernel]
    push_cast
    rfl
  exact betweenG a b (by decide +kernel) he (by rwa [q]) (by rwa [r])
    (by rw [r]; norm_num [gateScale]) (by rw [q]; norm_num [gateScale])
    (by unfold gateScale; linarith)

theorem corrected (he : 0 < e) (lo : 21/250 ≤ e) (hi : e ≤ 9/100) : Extra e he := by
  have a := Plus.of N090Plus_good (by unfold RawN.Includes; decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have b := Plus.of N084Plus_good (by unfold RawN.Includes; decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro s B M hs hM j hj
  refine betweenP a b (by decide +kernel) he ?_ ?_ hs hM hj
  · rw [show N084Plus.liftNum.e = 21/250 by decide +kernel]
    push_cast
    exact lo
  rw [show N090Plus.liftNum.e = 9/100 by decide +kernel]
  push_cast
  exact hi

theorem noise (he : 0 < e) (lo : 21/250 ≤ e) (hi : e ≤ 9/100) : HeldN e he := by
  have a := Lift.NodeN.of N090_good (by decide +kernel) (by decide +kernel)
  have b := Lift.NodeN.of N084_good (by decide +kernel) (by decide +kernel)
  refine betweenN a b (by decide +kernel) he ?_ ?_ (corrected he lo hi)
    (by unfold refund; linarith) (gate he lo hi)
  · rw [show N084.liftNum.e = 21/250 by decide +kernel]
    push_cast
    exact lo
  rw [show N090.liftNum.e = 9/100 by decide +kernel]
  push_cast
  exact hi

end Theory.KitaevCut.Count.Peak
