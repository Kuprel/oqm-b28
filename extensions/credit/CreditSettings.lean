import CreditRange
import CreditRows
import CreditTableConstants
import DepthSettings

set_option autoImplicit false
namespace Theory.KitaevCut.Count.Credit.Tables

def cfg : CreditSpec where
  G := rowG
  T := rowT
  R := rowR
  E := E₀
  w := w₂
  d := d₀
  ν := nuq
  δ := dnu
  c := cQ
  ν₁ := nuq₁
  δ₁ := dnu₁
  c₁ := cQ₁
  C := CQ

end Theory.KitaevCut.Count.Credit.Tables
