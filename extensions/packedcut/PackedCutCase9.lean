import PackedCutData

/-!
# A direct kernel check at 9 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
namespace Theory.KitaevCut.PackedCut
open Finset Matrix KitaevLimit Set SourcePoly Theory.KitaevCut.Localization
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  propose (source.parent.getD "." / "p9.txt") 9 1368 1354 `Theory.KitaevCut.PackedCut.case9

theorem check9 : checked 9 512 1368 1354 case9.p case9.q case9.w = true := by
  decide +kernel

end
end Theory.KitaevCut.PackedCut
