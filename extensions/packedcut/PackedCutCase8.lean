import PackedCutData

/-!
# A direct kernel check at 8 free bits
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
  propose (source.parent.getD "." / "p8.txt") 8 664 651 `Theory.KitaevCut.PackedCut.case8

theorem check8 : checked 8 256 664 651 case8.p case8.q case8.w = true := by
  decide +kernel

end
end Theory.KitaevCut.PackedCut
