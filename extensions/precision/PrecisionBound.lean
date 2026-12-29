import ProofAudit
import FineTrialBound

namespace Theory.KitaevCut.Trial

theorem precise : KitaevLimit.densityE (50000/106383) < 195/10^24 :=
  FineTrial.result.trans_lt (by norm_num)

end Theory.KitaevCut.Trial

#audit_theorem Theory.KitaevCut.Trial.E.fast_eq
#audit_theorem Theory.KitaevCut.Trial.E.piece
#audit_theorem Theory.KitaevCut.Trial.E.positive_sliced
#audit_theorem Theory.KitaevCut.Trial.Ink.sliced
#audit_theorem Theory.KitaevCut.Trial.precise
