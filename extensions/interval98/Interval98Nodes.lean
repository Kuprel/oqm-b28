import Interval98Extra
import TwinNodes
import W096Good
import W098Good
import N098Good
import Y098Good
import Y096Good
import G096WideGood
import G098Good

/-! Apply the four interpolation bounds with the same pair of rational endpoints. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1700000
namespace Theory.KitaevCut.Count.Interval98
open Window Cert
variable {e : ℝ}

theorem energy (lo : 12/125 ≤ e) (hi : e ≤ 49/500) : HeldW e E₀ w₁ w₂ d₀ := by
  refine betweenW (Lift.EndNode.skew W098_good (by decide +kernel))
    (Lift.EndNode.skew W096_good (by decide +kernel)) (by decide +kernel)
    (by linarith) ?_ ?_
  · rw [show W096.liftNum.e = 12/125 by decide +kernel]
    push_cast
    exact lo
  rw [show W098.liftNum.e = 49/500 by decide +kernel]
  push_cast
  exact hi

theorem gate (he : 0 < e) (lo : 12/125 ≤ e) (hi : e ≤ 49/500) : HeldGate e he := by
  have a := NodeG.of G098_good (by decide +kernel) (by decide +kernel)
  have b := NodeG.of G096Wide_good (by decide +kernel) (by decide +kernel)
  have q : (G096Wide.liftNum.e:ℝ) = 12/125 := by
    rw [show G096Wide.liftNum.e = 12/125 by decide +kernel]
    push_cast
    rfl
  have r : (G098.liftNum.e:ℝ) = 49/500 := by
    rw [show G098.liftNum.e = 49/500 by decide +kernel]
    push_cast
    rfl
  exact betweenG a b (by decide +kernel) he (by rwa [q]) (by rwa [r])
    (by rw [r]; norm_num [gateScale]) (by rw [q]; norm_num [gateScale])
    (by unfold gateScale; linarith)

theorem corrected (he : 0 < e) (lo : 12/125 ≤ e) (hi : e ≤ 49/500) : Extra e he := by
  have a := Plus.of Y098_good
    (by decide +kernel) (by decide +kernel)
  have b := Plus.of Y096_good
    (by decide +kernel) (by decide +kernel)
  intro s B M hs hM j hj
  refine betweenP a b (by decide +kernel) he ?_ ?_ hs hM hj
  · rw [show Y096.liftNum.e = 12/125 by decide +kernel]
    push_cast
    exact lo
  rw [show Y098.liftNum.e = 49/500 by decide +kernel]
  push_cast
  exact hi

theorem noise (he : 0 < e) (lo : 12/125 ≤ e) (hi : e ≤ 49/500) : HeldN e he := by
  have a := Lift.NodeN.of N098_good (by decide +kernel) (by decide +kernel)
  have b := Lift.NodeN.of N096_good (by decide +kernel) (by decide +kernel)
  refine betweenN a b (by decide +kernel) he ?_ ?_ (corrected he lo hi)
    (by unfold refund; linarith) (gate he lo hi)
  · rw [show N096.liftNum.e = 12/125 by decide +kernel]
    push_cast
    exact lo
  rw [show N098.liftNum.e = 49/500 by decide +kernel]
  push_cast
  exact hi

end Theory.KitaevCut.Count.Interval98
