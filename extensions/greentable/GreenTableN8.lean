import GreenTableMake

/-!
# The periodic comparison on 8 sites
-/

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 4000000000
namespace Theory.KitaevPauli.Ring.GreenTable
open Survival UnsolvedTargets GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

run_cmd Lean.Elab.Command.liftCoreM do
  build 8 96 `Theory.KitaevPauli.Ring.GreenTable.data8

theorem pass8 : check 5 15 96 data8 = true := by
  decide +kernel

theorem valid8 : GreenRows.Valid 5 := check_sound pass8

end
end Theory.KitaevPauli.Ring.GreenTable
