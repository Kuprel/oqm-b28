import InsetGainPoint
import InsetGainRemaining

/-!
# Reduction at 100000/212943 to the boundary tests
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Gain
open Ends.Automata Machine.Dyadic KitaevLimit Set
noncomputable section

structure Boundaries : Prop where
  low : Boundary (12943/100000) 1.01175 WindowPoint.low V0 false
  high : Boundary (12943/100000) 1.0125 WindowPoint.high V1 true

structure Changes : Prop where
  low : SmallChange (12943/100000) 1.01175 WindowPoint.low.K start₁ V0
  high : SmallChange (12943/100000) 1.0125 WindowPoint.high.K start₁ V1

theorem Changes.derivatives (t : Changes) (h : Boundaries) : Storage.Derivatives :=
  ⟨h.low.complete t.low,h.high.complete t.high⟩

theorem Changes.second (t : Changes) (a : Storage.Tested) (h : Boundaries) : Ends.Automata.Second :=
  a.second (t.derivatives h)

theorem Changes.result (t : Changes) (a : Storage.Tested) (h : Boundaries) :
    densityE (100000/212943) = 0 ∧
      ∀ n, NegativeAt (12943/100000) n ∧ (D (12943/100000) n).det ≠ 0 :=
  (t.second a h).result

theorem Changes.first_zero (t : Changes) (a : Storage.Tested) (h : Boundaries) {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    p ≤ 100000/212943 ∧ p < 0.46961 :=
  (t.second a h).first_zero hp

end
end Theory.KitaevCut.Inset.Machine.Gain
