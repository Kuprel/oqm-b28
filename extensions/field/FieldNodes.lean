import FieldExtra
import PeakNodes
import W090FinalGood
import W092Good
import N092Good
import B092Good
import B090Good
import G090Good
import G092Good

/-! Apply the four interpolation bounds with the same pair of rational endpoints. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1700000
namespace Theory.KitaevCut.Count.Field
open Window Cert
variable {e : ℝ}

theorem energy (lo : 9/100 ≤ e) (hi : e ≤ 23/250) : HeldW e E₀ w₁ w₂ d₀ := by
  refine betweenW (Lift.NodeW.wide W092_good (by decide +kernel))
    (Lift.NodeW.wide W090Final_good (by decide +kernel)) (by decide +kernel)
    (by linarith) ?_ ?_
  · rw [show W090Final.liftNum.e = 9/100 by decide +kernel]
    push_cast
    exact lo
  rw [show W092.liftNum.e = 23/250 by decide +kernel]
  push_cast
  exact hi

theorem gate (he : 0 < e) (lo : 9/100 ≤ e) (hi : e ≤ 23/250) : HeldGate e he := by
  have a := NodeG.of G092_good (by decide +kernel) (by decide +kernel)
  have b := NodeG.of G090_good (by decide +kernel) (by decide +kernel)
  have q : (G090.liftNum.e:ℝ) = 9/100 := by
    rw [show G090.liftNum.e = 9/100 by decide +kernel]
    push_cast
    rfl
  have r : (G092.liftNum.e:ℝ) = 23/250 := by
    rw [show G092.liftNum.e = 23/250 by decide +kernel]
    push_cast
    rfl
  exact betweenG a b (by decide +kernel) he (by rwa [q]) (by rwa [r])
    (by rw [r]; norm_num [gateScale]) (by rw [q]; norm_num [gateScale])
    (by unfold gateScale; linarith)

theorem corrected (he : 0 < e) (lo : 9/100 ≤ e) (hi : e ≤ 23/250) : Extra e he := by
  have a := Plus.of B092_good B092_includes
    (by decide +kernel) (by decide +kernel)
  have b := Plus.of B090_good B090_includes
    (by decide +kernel) (by decide +kernel)
  intro s B M hs hM j hj
  refine betweenP a b (by decide +kernel) he ?_ ?_ hs hM hj
  · rw [show B090.liftNum.e = 9/100 by decide +kernel]
    push_cast
    exact lo
  rw [show B092.liftNum.e = 23/250 by decide +kernel]
  push_cast
  exact hi

theorem noise (he : 0 < e) (lo : 9/100 ≤ e) (hi : e ≤ 23/250) : HeldN e he := by
  have a := Lift.NodeN.of N092_good (by decide +kernel) (by decide +kernel)
  have b := Lift.NodeN.of N090_good (by decide +kernel) (by decide +kernel)
  refine betweenN a b (by decide +kernel) he ?_ ?_ (corrected he lo hi)
    (by unfold refund; linarith) (gate he lo hi)
  · rw [show N090.liftNum.e = 9/100 by decide +kernel]
    push_cast
    exact lo
  rw [show N092.liftNum.e = 23/250 by decide +kernel]
  push_cast
  exact hi

end Theory.KitaevCut.Count.Field
