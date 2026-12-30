import InsetStrictStoreTransport
import InsetStrictStoreAllCol
import InsetStrictStoreAllRow

/-!
# The 2542-dimensional residual at ε=0.12766

The bound uses only the integer row tests and the storage estimate.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Guard Machine.Dyadic Ends.Automata KitaevLimit Set
noncomputable section

theorem column_tests : Valid source 635 table := ⟨allCol,vectors_ok⟩

theorem row_tests : RowsValid source 635 table X := ⟨column_tests,by decide,allRow⟩

theorem tested : Tested := from_rows row_tests initialCost

theorem residual : AtMost 1.0125 5.938e-9 (G (12766/100000) strictStart) := tested.norm

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
