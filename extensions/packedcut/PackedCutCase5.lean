import PackedCutData

/-!
# A direct kernel check at 5 free bits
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
  propose (source.parent.getD "." / "p5.txt") 5 80 70 `Theory.KitaevCut.PackedCut.case5

theorem check5 : checked 5 32 80 70 case5.p case5.q case5.w = true := by
  decide +kernel

end
end Theory.KitaevCut.PackedCut
