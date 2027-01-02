import ProofAudit
import CrownClose
import CrownGroup0
import CrownGroup1
import CrownGroup2
import CrownGroup3

set_option autoImplicit false
namespace Theory.KitaevCut.Trial.Crown
open Set KitaevLimit

theorem records : Records := by
  constructor
  · convert CrownGroup0.bound using 1 <;> norm_num
  · convert CrownGroup1.bound using 1 <;> norm_num
  · convert CrownGroup2.bound using 1 <;> norm_num
  · convert CrownGroup3.bound using 1 <;> norm_num

theorem profile :
    (∀ x ∈ Icc 0.464 (1/2 : ℝ), densityE x < 2/10^9) ∧
    (∀ x ∈ Icc 0.467 (1/2 : ℝ), densityE x < 6.8/10^10) ∧
    (∀ x ∈ Icc 0.47 (1/2 : ℝ), densityE x < 4.33/10^10) :=
  ⟨fun x hx => (records.two.height x hx).trans_lt (by norm_num),
   fun x hx => (records.three.height x hx).trans_lt (by norm_num),
   fun x hx => (records.four.height x hx).trans_lt (by norm_num)⟩

end Theory.KitaevCut.Trial.Crown

#audit_theorem CrownGroup0.bound
#audit_theorem CrownGroup1.bound
#audit_theorem CrownGroup2.bound
#audit_theorem CrownGroup3.bound
#audit_theorem Theory.KitaevCut.Trial.Crown.scale
#audit_theorem Theory.KitaevCut.Trial.Crown.Support.interpolate
#audit_theorem Theory.KitaevCut.Trial.Crown.Support.density
#audit_theorem Theory.KitaevCut.Trial.Crown.endpoint
#audit_theorem Theory.KitaevCut.Trial.Crown.tile
#audit_theorem Theory.KitaevCut.Trial.Crown.start
#audit_theorem Theory.KitaevCut.Trial.Crown.Records.after
#audit_theorem Theory.KitaevCut.Trial.Crown.records
#audit_theorem Theory.KitaevCut.Trial.Crown.profile
