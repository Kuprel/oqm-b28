import ProofAudit
import TrialWitness

namespace Theory.KitaevCut.Trial

theorem small : KitaevLimit.densityE (50000/106383) < 227/10^18 :=
  TrialWitness.result.trans_lt (by norm_num)

end Theory.KitaevCut.Trial

#audit_theorem Theory.KitaevCut.Trial.of_ensembles
#audit_theorem Theory.KitaevCut.Trial.Trials.step
#audit_theorem Theory.KitaevCut.Trial.variational
#audit_theorem Theory.KitaevCut.Trial.E.positive
#audit_theorem Theory.KitaevCut.Trial.Ink.bound
#audit_theorem Theory.KitaevCut.Trial.small
