import GreenPackSeed11

/-!
# Packed verification at 11 sites
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

set_option maxRecDepth 65000
set_option maxHeartbeats 4000000000

theorem band11_0 : batch (work 8 93 552 1112 rows11) 0 24 = true := by
  decide +kernel

theorem band11_24 : batch (work 8 93 552 1112 rows11) 24 48 = true := by
  decide +kernel

theorem band11_48 : batch (work 8 93 552 1112 rows11) 48 72 = true := by
  decide +kernel

theorem band11_72 : batch (work 8 93 552 1112 rows11) 72 96 = true := by
  decide +kernel

theorem band11_96 : batch (work 8 93 552 1112 rows11) 96 120 = true := by
  decide +kernel

theorem band11_120 : batch (work 8 93 552 1112 rows11) 120 144 = true := by
  decide +kernel

theorem band11_144 : batch (work 8 93 552 1112 rows11) 144 168 = true := by
  decide +kernel

theorem band11_168 : batch (work 8 93 552 1112 rows11) 168 189 = true := by
  decide +kernel

theorem valid11 : GreenRows.Valid 8 :=
  success pass11
    (join (join (join (join (join (join (join band11_0 band11_24) band11_48) band11_72) band11_96) band11_120) band11_144) band11_168)

end
end Theory.KitaevPauli.Ring.GreenPack
