import FrontNode
import W084Good
import N084Good
import N084PlusGood

/-! Connect the three matrices to the same rational parameter. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevCut.Count.Front
open Cert

theorem energy : HeldW (21/250) E₀ w₁ w₂ d₀ :=
  from_energy (a := 21/250) (Lift.NodeW.wide W084_good (by decide +kernel))
    (by decide +kernel) (by norm_num)

theorem corrected : Extra (21/250) (by norm_num) :=
  from_extra (a := 21/250) N084Plus_good (by unfold RawN.Includes; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)

theorem noise : HeldN (21/250) (by norm_num) :=
  from_noise (a := 21/250) (Lift.NodeN.of N084_good (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by norm_num) corrected

end Theory.KitaevCut.Count.Front
