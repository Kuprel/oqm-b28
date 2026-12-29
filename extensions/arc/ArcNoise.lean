import ArcExtra
import FrontNodes
import N078Good
import N078PlusGood

set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevCut.Count.Arc
open Window Cert Front
open Band (Plus)

variable {e : ℝ}

theorem noise (he : 0 < e) (lo : 39/500 ≤ e) (hi : e ≤ 21/250) : Front.HeldN e he := by
  have a := Lift.NodeN.of N084_good (by decide +kernel) (by decide +kernel)
  have b := Lift.NodeN.of N078_good (by decide +kernel) (by decide +kernel)
  refine betweenN a b (by decide +kernel) he ?_ ?_ ?_
  · rw [show N078.liftNum.e = 39/500 by decide +kernel]
    push_cast
    linarith
  · rw [show N084.liftNum.e = 21/250 by decide +kernel]
    push_cast
    exact hi
  have c := Plus.of N084Plus_good (by unfold RawN.Includes; decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have d := Plus.of N078Plus_good (by unfold RawN.Includes; decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro s B M hs hM j hj
  refine betweenP c d (by decide +kernel) he ?_ ?_ hs hM hj
  · rw [show N078Plus.liftNum.e = 39/500 by decide +kernel]
    push_cast
    exact lo
  rw [show N084Plus.liftNum.e = 21/250 by decide +kernel]
  push_cast
  exact hi

end Theory.KitaevCut.Count.Arc
