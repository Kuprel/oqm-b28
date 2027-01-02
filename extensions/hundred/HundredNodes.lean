import HundredExtra
import Interval98Nodes
import W100Good
import G100Good
import N100Good
import Y100Good

/-! The same interpolation parameter controls the two charge bounds and the ordinary noise.
The squared-count estimate is uniform on the whole interval. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2700000
namespace Theory.KitaevCut.Count.Hundred
open Window Cert
variable {e t : ℝ}

theorem energy (t0 : 0 ≤ t) (t1 : t ≤ 1) (he : 0 < coupling t) :
    HeldW (coupling t) (energyAt t) first (costAt t) (shiftAt t) :=
  betweenW (Lift.EndNode.skew W100_good (by decide +kernel))
    (Lift.EndNode.skew W098_good (by decide +kernel)) (by decide +kernel) t0 t1 he

theorem gate (he : 0 < e) (lo : 49/500 ≤ e) (hi : e ≤ 1/10) : HeldGate e he := by
  have a := NodeG.of G100_good (by decide +kernel) (by decide +kernel)
  have b := NodeG.of G098_good (by decide +kernel) (by decide +kernel)
  have q : (G098.liftNum.e:ℝ) = 49/500 := by
    rw [show G098.liftNum.e = 49/500 by decide +kernel]
    push_cast
    rfl
  have r : (G100.liftNum.e:ℝ) = 1/10 := by
    rw [show G100.liftNum.e = 1/10 by decide +kernel]
    push_cast
    rfl
  exact betweenG a b (by decide +kernel) he (by rwa [q]) (by rwa [r])
    (by rw [r]; norm_num [gateScale]) (by rw [q]; norm_num [gateScale])
    (by unfold gateScale; linarith)

theorem corrected (t0 : 0 ≤ t) (t1 : t ≤ 1) (he : 0 < coupling t) : Extra (coupling t) he t := by
  have a := Plus.of Y100_good (by decide +kernel) (by decide +kernel)
  have b := Plus.of Y098_good (by decide +kernel) (by decide +kernel)
  intro s B M hs hM k hk
  exact betweenP a b (by decide +kernel) t0 t1 he hs hM hk

theorem noise (t0 : 0 ≤ t) (t1 : t ≤ 1) (he : 0 < coupling t) : HeldN (coupling t) he t := by
  have a := Lift.NodeN.of N100_good (by decide +kernel) (by decide +kernel)
  have b := Lift.NodeN.of N098_good (by decide +kernel) (by decide +kernel)
  exact betweenN a b (by decide +kernel) t0 t1 he (corrected t0 t1 he)
    (gate he (by unfold coupling; linarith) (by unfold coupling; linarith))

end Theory.KitaevCut.Count.Hundred
