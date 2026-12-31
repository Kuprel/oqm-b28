import InsetStoreTransport
import InsetStoreAllCol
import InsetStoreAllRow

/-!
# The 4462-dimensional residual at ε=0.12943

Only the conclusions that take Derivatives have external hypotheses.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Storage
open Guard Machine.Dyadic Ends.Automata KitaevLimit Set
noncomputable section

theorem column_tests : Valid source 1115 table := ⟨allCol,vectors_ok⟩

theorem row_tests : RowsValid source 1115 table X := ⟨column_tests,by decide,allRow⟩

theorem tested : Tested := from_rows row_tests initialCost

theorem residual : AtMost 1.0125 4.562e-9 (G (12943/100000) start₁) := tested.norm

theorem result (h : Derivatives) :
    densityE (100000/212943) = 0 ∧
    ∀ n, NegativeAt (12943/100000) n ∧ (D (12943/100000) n).det ≠ 0 :=
  (tested.second h).result

theorem sites_503 (h : Derivatives) :
    NegativeAt (12943/100000) 502 ∧ (D (12943/100000) 502).det ≠ 0 :=
  (tested.second h).sites_503

theorem first_zero (h : Derivatives) {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    p ≤ 100000/212943 ∧ p < 0.46961 :=
  (tested.second h).first_zero hp

end
end Theory.KitaevCut.Inset.Machine.Storage
