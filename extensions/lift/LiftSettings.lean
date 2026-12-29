import LiftRange
import LiftRows
import LiftTableConstants
import DepthSettings

set_option autoImplicit false
namespace Theory.KitaevCut.Count.Lift.Tables

def cfg : LiftSpec where
  G := rowG
  R := rowR
  E := E₀
  w := w₂
  d := d₀
  ν := nuq
  δ := dnu
  c := cQ
  C := CQ

end Theory.KitaevCut.Count.Lift.Tables
