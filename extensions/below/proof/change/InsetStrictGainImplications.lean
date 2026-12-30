import InsetStrictGainPoint

/-!
# Reduction at 50000/106383 to the boundary tests
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Ends.Automata Machine.Dyadic KitaevLimit Set
noncomputable section

structure Changes : Prop where
  low : SmallChange (12766/100000) 1.01175 StrictPoint.low.K strictStart V0
  high : SmallChange (12766/100000) 1.0125 StrictPoint.high.K strictStart V1

end
end Theory.KitaevCut.Inset.Machine.StrictGain
