import ProofAudit
import Kitaev.Modulus
import Zero

/-! Bound any return to positive energy density after a zero above 0.4601.
Only the upper certificate is needed once such a zero is given. -/

set_option autoImplicit false
namespace Theory.KitaevLimit
open Set

theorem density_after_zero {p α : ℝ} (hp : 0.4601 < p) (zp : densityE p = 0)
    (hx : α ∈ Icc p (1/2 : ℝ)) : densityE α < 0.000346147 := by
  rcases le_total α (500/1031) with h | h
  · exact density_return hp zp (KitaevCut.density_zero_range le_rfl (by norm_num)) ⟨hx.1, h⟩
  rw [KitaevCut.density_zero_range h hx.2]
  norm_num

end Theory.KitaevLimit

#audit_theorem Theory.KitaevLimit.density_between_zeros
#audit_theorem Theory.KitaevLimit.density_sum_between_zeros
#audit_theorem Theory.KitaevLimit.density_return
#audit_theorem Theory.KitaevLimit.density_after_zero
