import GreenPackGenerate

/-!
# Packed inputs for 12 sites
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

run_cmd Lean.Elab.Command.liftCoreM do
  propose 12 2120 `Theory.KitaevPauli.Ring.GreenPack.rows12

theorem pass12 : basic 9 171 1056 2120 rows12 = true := by
  decide +kernel

end
end Theory.KitaevPauli.Ring.GreenPack
