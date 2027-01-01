import PackedCutData

/-!
# A direct kernel check at 3 free bits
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
  propose (source.parent.getD "." / "p3.txt") 3 24 16 `Theory.KitaevCut.PackedCut.case3

theorem check3 : checked 3 8 24 16 case3.p case3.q case3.w = true := by
  decide +kernel

end
end Theory.KitaevCut.PackedCut
