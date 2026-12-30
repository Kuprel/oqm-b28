import InsetStrictAll
import InsetGuardResidual


/-!
# The 635-state series at ε = 0.12766
-/

set_option autoImplicit false
set_option maxRecDepth 10000
namespace Theory.KitaevCut.Inset.Machine.Dyadic
noncomputable def strictStart := strictData.W 635 (12766/100000)
end Theory.KitaevCut.Inset.Machine.Dyadic

namespace Theory.KitaevCut.Inset.Machine.Guard.Strict
open Machine.Dyadic Ends.Automata KitaevLimit Set
noncomputable section

def machine := actual accepted (12766/100000)

theorem seeded : machine.Seed (12766/100000) 1.0125 :=
  accepted.seed _ _ _ strictData_positive

theorem ends : machine.Ends := accepted.ends _

theorem series : machine.W = strictStart := accepted.eq_series _

theorem weighted : Weighted 1.0125 strictStart := accepted.weighted _

theorem decay : Decays strictStart := weighted.decay (by norm_num)

def runs : Runs strictStart := accepted.runs (12766/100000)


end
end Theory.KitaevCut.Inset.Machine.Guard.Strict
