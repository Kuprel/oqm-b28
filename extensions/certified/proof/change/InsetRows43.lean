import InsetBudget43
import InsetGainComplete
import InsetStoreComplete

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.WindowCertified
open Machine Guard Dyadic Ends.Automata Galerkin
noncomputable section

theorem start : Guard.machine.Seed (12943/100000) 1.0125 := Guard.seeded

theorem residual : AtMost 1.0125 4.562e-9 (G (12943/100000) start₁) :=
  Machine.Storage.residual

theorem change0 : SmallChange (12943/100000) 1.01175 low.K start₁ Gain.V0 :=
  Gain.at_lower

theorem change1 : SmallChange (12943/100000) 1.0125 high.K start₁ Gain.V1 :=
  Gain.at_upper

end
end Theory.KitaevCut.Inset.WindowCertified

