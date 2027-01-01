import PackedCutData

/-!
# A scalar input for 11 free bits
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
  propose (source.parent.getD "." / "p11.txt") 11 5872 5858 `Theory.KitaevCut.PackedCut.case11


end
end Theory.KitaevCut.PackedCut
