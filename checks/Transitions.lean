import ProofAudit
import Kitaev.Cut.Transitions

/-! Check the sign criterion and the determinant tests for both B28 questions. -/

#audit_theorem Theory.KitaevCut.Join.Test.double
#audit_theorem Theory.KitaevCut.Join.Test.lower
#audit_theorem Theory.KitaevCut.cut_attained
#audit_theorem Theory.KitaevCut.density_of_test
#audit_theorem Theory.KitaevCut.positive_of_signed
#audit_theorem Theory.KitaevCut.positive_of_singular
#audit_theorem Theory.KitaevCut.zero_iff_negative
#audit_theorem Theory.KitaevCut.root_energy
#audit_theorem Theory.KitaevCut.bulk_zero_of_roots
#audit_theorem Theory.KitaevCut.lastRoot_greatest
#audit_theorem Theory.KitaevCut.lastRoot_strictAnti
#audit_theorem Theory.KitaevCut.lastRoot_tendsto
#audit_theorem Theory.KitaevCut.first_zero_from_roots
#audit_theorem Theory.KitaevCut.target_iff
#audit_theorem Theory.KitaevCut.transition_of_roots
#audit_theorem Theory.KitaevCut.transition_iff
#audit_theorem Theory.KitaevCut.maximal_zero_interval
#audit_theorem Theory.KitaevCut.single_iff_limits
#audit_theorem Theory.KitaevCut.single_iff_width
#audit_theorem Theory.KitaevCut.third_root
#audit_theorem Theory.KitaevCut.single_of_at_most_two
#audit_theorem Theory.KitaevCut.single_iff_separation
#audit_theorem Theory.KitaevCut.target_iff_roots
#audit_theorem Theory.KitaevCut.single_of_two_in_window
