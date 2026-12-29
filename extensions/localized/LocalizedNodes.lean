import LocalizedExtra
import FieldNodes
import W092Good
import W094Good
import N094Good
import B094Good
import B092Good
import G092Good
import G094Good

/-! Apply the four interpolation bounds with the same pair of rational endpoints. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1700000
namespace Theory.KitaevCut.Count.Localized
open Window Cert
variable {e : ℝ}

theorem energy (lo : 23/250 ≤ e) (hi : e ≤ 47/500) : HeldW e E₀ w₁ w₂ d₀ := by
  refine betweenW (Lift.NodeW.wide W094_good (by decide +kernel))
    (Lift.NodeW.wide W092_good (by decide +kernel)) (by decide +kernel)
    (by linarith) ?_ ?_
  · rw [show W092.liftNum.e = 23/250 by decide +kernel]
    push_cast
    exact lo
  rw [show W094.liftNum.e = 47/500 by decide +kernel]
  push_cast
  exact hi

theorem gate (he : 0 < e) (lo : 23/250 ≤ e) (hi : e ≤ 47/500) : HeldGate e he := by
  have a := NodeG.of G094_good (by decide +kernel) (by decide +kernel)
  have b := NodeG.of G092_good (by decide +kernel) (by decide +kernel)
  have q : (G092.liftNum.e:ℝ) = 23/250 := by
    rw [show G092.liftNum.e = 23/250 by decide +kernel]
    push_cast
    rfl
  have r : (G094.liftNum.e:ℝ) = 47/500 := by
    rw [show G094.liftNum.e = 47/500 by decide +kernel]
    push_cast
    rfl
  exact betweenG a b (by decide +kernel) he (by rwa [q]) (by rwa [r])
    (by rw [r]; norm_num [gateScale]) (by rw [q]; norm_num [gateScale])
    (by unfold gateScale; linarith)

theorem corrected (he : 0 < e) (lo : 23/250 ≤ e) (hi : e ≤ 47/500) : Extra e he := by
  have a := Plus.of B094_good B094_includes
    (by decide +kernel) (by decide +kernel)
  have b := Plus.of B092_good B092_includes
    (by decide +kernel) (by decide +kernel)
  intro s B M hs hM j hj
  refine betweenP a b (by decide +kernel) he ?_ ?_ hs hM hj
  · rw [show B092.liftNum.e = 23/250 by decide +kernel]
    push_cast
    exact lo
  rw [show B094.liftNum.e = 47/500 by decide +kernel]
  push_cast
  exact hi

theorem noise (he : 0 < e) (lo : 23/250 ≤ e) (hi : e ≤ 47/500) : HeldN e he := by
  have a := Lift.NodeN.of N094_good (by decide +kernel) (by decide +kernel)
  have b := Lift.NodeN.of N092_good (by decide +kernel) (by decide +kernel)
  refine betweenN a b (by decide +kernel) he ?_ ?_ (corrected he lo hi)
    (by unfold refund; linarith) (gate he lo hi)
  · rw [show N092.liftNum.e = 23/250 by decide +kernel]
    push_cast
    exact lo
  rw [show N094.liftNum.e = 47/500 by decide +kernel]
  push_cast
  exact hi

end Theory.KitaevCut.Count.Localized
