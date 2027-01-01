import PackedCutData

/-!
# A direct kernel check at 10 free bits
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
  propose (source.parent.getD "." / "p10.txt") 10 2900 2885 `Theory.KitaevCut.PackedCut.case10

theorem check10 : checked 10 1024 2900 2885 case10.p case10.q case10.w = true := by
  decide +kernel

end
end Theory.KitaevCut.PackedCut
