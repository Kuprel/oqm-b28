import PackedCutData

/-!
# A direct kernel check at 4 free bits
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
  propose (source.parent.getD "." / "p4.txt") 4 40 31 `Theory.KitaevCut.PackedCut.case4

theorem check4 : checked 4 16 40 31 case4.p case4.q case4.w = true := by
  decide +kernel

end
end Theory.KitaevCut.PackedCut
