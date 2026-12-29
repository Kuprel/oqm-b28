import ProofAudit
import Kitaev.Cut.Roots
import Kitaev.Modulus
import Bound46010
import Zero

/-! Place the limiting first root between the two certified couplings. -/
set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Set KitaevLimit

theorem root_bracket :
    31/500 ≤ rootLimit ∧ rootLimit < 798/4601 ∧
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p ∧
      0.4601 + 2/10^28 < p ∧ p ≤ 1/(2+rootLimit) ∧ 1/(2+rootLimit) ≤ 500/1031 ∧
      (6/47 < rootLimit → p < 0.47) := by
  obtain ⟨p, hp, hleast⟩ := KitaevSpin46010.covered.least
  have lo : 31/500 ≤ rootLimit := by
    apply le_rootLimit_of_square
    intro z hz n
    exact ⟨1/1000, by norm_num, square_lower hz.1 hz.2 n⟩
  have h := first_zero_le_root_endpoint hleast
  have hd : 0 < 2 + rootLimit := by linarith
  have hi := (lt_div_iff₀ hd).mp (hp.trans_le h)
  have margin := zero_margin (KitaevSpin46010.covered ⟨by norm_num, le_rfl⟩)
    ⟨hp.le, hleast.1.1.2⟩ hleast.1.2
  refine ⟨lo, by linarith, p, hleast, margin, h, (div_le_iff₀ hd).mpr (by linarith), ?_⟩
  intro h47
  exact h.trans_lt ((div_lt_iff₀ hd).mpr (by linarith))

end Theory.KitaevCut

#audit_theorem Theory.KitaevCut.root_bracket
