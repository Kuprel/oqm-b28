import BandExtra
import W071Good
import W074Good
import W078Good
import N070Good
import N078Good
import N071PlusGood
import N078PlusGood

/-! Numeric checks for the two energy intervals and the two noise bounds. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevCut.Count.Band
open Window Cert

variable {e : ℝ}

theorem energy (lo : 71/1000 ≤ e) (hi : e ≤ 39/500) :
    HeldW e E₀ w₁ w₂ d₀ := by
  have he : 0 < e := by linarith
  have mid : (W074.liftNum.e:ℝ) = 37/500 := by
    rw [show W074.liftNum.e = 37/500 by decide +kernel]
    norm_num
  have middle := Lift.NodeW.of W074_good (by decide +kernel)
  rcases le_total e (37/500) with h | h
  · apply betweenW middle (Lift.NodeW.of W071_good (by decide +kernel))
      (by decide +kernel) he _ (by rwa [mid])
    rw [show W071.liftNum.e = 71/1000 by decide +kernel]
    push_cast
    exact lo
  apply betweenW (Lift.NodeW.of W078_good (by decide +kernel)) middle
    (by decide +kernel) he (by rwa [mid])
  rw [show W078.liftNum.e = 39/500 by decide +kernel]
  push_cast
  exact hi

theorem noise (he : 0 < e) (lo : 71/1000 ≤ e) (hi : e ≤ 39/500) : HeldN e he := by
  have a := Lift.NodeN.of N078_good (by decide +kernel) (by decide +kernel)
  have b := Lift.NodeN.of N070_good (by decide +kernel) (by decide +kernel)
  refine betweenN a b (by decide +kernel) he ?_ ?_ ?_
  · rw [show N070.liftNum.e = 7/100 by decide +kernel]
    push_cast
    linarith
  · rw [show N078.liftNum.e = 39/500 by decide +kernel]
    push_cast
    exact hi
  have c := Plus.of N078Plus_good (by unfold RawN.Includes; decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have d := Plus.of N071Plus_good (by unfold RawN.Includes; decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro s B M hs hM j hj
  refine betweenP c d (by decide +kernel) he ?_ ?_ hs hM hj
  · rw [show N071Plus.liftNum.e = 71/1000 by decide +kernel]
    push_cast
    exact lo
  rw [show N078Plus.liftNum.e = 39/500 by decide +kernel]
  push_cast
  exact hi

end Theory.KitaevCut.Count.Band
