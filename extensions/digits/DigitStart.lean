import DigitData
import DigitCheck

/-!
# The row test at six sites
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
namespace Theory.KitaevCut.Products.Rays
open _root_.Theory.KitaevCut.Products Matrix
noncomputable section


def test5 : Fin 793 → Evidence 793 → Bool := testRow rays5 images5 dualA5 dualB5 gram5

theorem test5_true (i : Fin 793) (w : Evidence 793) (h : test5 i w = true) : rowOK rays5 i :=
  testRow_true dim5 field5 smallA5 smallB5 smallG5 dualA5_eq dualB5_eq gram5_eq
    (u := images5) (fun _ => rfl) i w h

end
end Theory.KitaevCut.Products.Rays
