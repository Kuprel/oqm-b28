import CreditNode
import W078Good
import N078Good
import N078PlusGood

/-! Connect the three matrices to the same rational parameter. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevCut.Count.Credit
open Cert

theorem energy : HeldW (39/500) E₀ w₁ w₂ d₀ :=
  from_energy (a := 39/500) (Lift.NodeW.of W078_good (by decide +kernel))
    (by decide +kernel) (by norm_num)

theorem corrected : Extra (39/500) (by norm_num) :=
  from_extra (a := 39/500) N078Plus_good (by unfold RawN.Includes; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

theorem noise : HeldN (39/500) (by norm_num) :=
  from_noise (a := 39/500) (Lift.NodeN.of N078_good (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by norm_num) corrected

end Theory.KitaevCut.Count.Credit
