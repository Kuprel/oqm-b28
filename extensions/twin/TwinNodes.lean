import TwinExtra
import LocalizedNodes
import W094Good
import W096Good
import N096Good
import Y096Good
import Y094Good
import G094Good
import G096Good

/-! Apply the four interpolation bounds with the same pair of rational endpoints. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1700000
namespace Theory.KitaevCut.Count.Twin
open Window Cert
variable {e : ℝ}

theorem energy (lo : 47/500 ≤ e) (hi : e ≤ 12/125) : HeldW e E₀ w₁ w₂ d₀ := by
  refine betweenW (Lift.EndNode.skew W096_good (by decide +kernel))
    (Lift.NodeW.wide W094_good (by decide +kernel)).asEnd (by decide +kernel)
    (by linarith) ?_ ?_
  · rw [show W094.liftNum.e = 47/500 by decide +kernel]
    push_cast
    exact lo
  rw [show W096.liftNum.e = 12/125 by decide +kernel]
  push_cast
  exact hi

theorem gate (he : 0 < e) (lo : 47/500 ≤ e) (hi : e ≤ 12/125) : HeldGate e he := by
  have a := NodeG.of G096_good (by decide +kernel) (by decide +kernel)
  have b := NodeG.of G094_good (by decide +kernel) (by decide +kernel)
  have q : (G094.liftNum.e:ℝ) = 47/500 := by
    rw [show G094.liftNum.e = 47/500 by decide +kernel]
    push_cast
    rfl
  have r : (G096.liftNum.e:ℝ) = 12/125 := by
    rw [show G096.liftNum.e = 12/125 by decide +kernel]
    push_cast
    rfl
  exact betweenG a b (by decide +kernel) he (by rwa [q]) (by rwa [r])
    (by rw [r]; norm_num [gateScale]) (by rw [q]; norm_num [gateScale])
    (by unfold gateScale; linarith)

theorem corrected (he : 0 < e) (lo : 47/500 ≤ e) (hi : e ≤ 12/125) : Extra e he := by
  have a := Plus.of Y096_good
    (by decide +kernel) (by decide +kernel)
  have b := Plus.of Y094_good
    (by decide +kernel) (by decide +kernel)
  intro s B M hs hM j hj
  refine betweenP a b (by decide +kernel) he ?_ ?_ hs hM hj
  · rw [show Y094.liftNum.e = 47/500 by decide +kernel]
    push_cast
    exact lo
  rw [show Y096.liftNum.e = 12/125 by decide +kernel]
  push_cast
  exact hi

theorem noise (he : 0 < e) (lo : 47/500 ≤ e) (hi : e ≤ 12/125) : HeldN e he := by
  have a := Lift.NodeN.of N096_good (by decide +kernel) (by decide +kernel)
  have b := Lift.NodeN.of N094_good (by decide +kernel) (by decide +kernel)
  refine betweenN a b (by decide +kernel) he ?_ ?_ (corrected he lo hi)
    (by unfold refund; linarith) (gate he lo hi)
  · rw [show N094.liftNum.e = 47/500 by decide +kernel]
    push_cast
    exact lo
  rw [show N096.liftNum.e = 12/125 by decide +kernel]
  push_cast
  exact hi

end Theory.KitaevCut.Count.Twin
