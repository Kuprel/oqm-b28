import WindowTest
import RootLimit

/-! Combine the new upper bound with the verified spin lower bound. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Wide
open Set KitaevLimit

theorem bracket :
    8/125 ≤ rootLimit ∧ rootLimit ≤ lastLimit ∧ lastLimit < 798/4601 ∧
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p ∧
      0.4601 + 2/10^28 < p ∧ p = 1/(2+lastLimit) ∧
      p ≤ 1/(2+rootLimit) ∧ 1/(2+rootLimit) ≤ 125/258 ∧ 125/258 < (0.4845:ℝ) ∧
      (∀ α ∈ Icc (125/258) (1/2 : ℝ), densityE α = 0) ∧
      (∀ α ∈ Icc p (1/2 : ℝ), densityE α < 990423841/2969625847682) := by
  obtain ⟨_,_,p,hp,lo,le,_,_⟩ := root_bracket
  have pos : 0.4601 < p := by linarith
  have h := limit_lower
  have gt := h.trans rootLimit_le_lastLimit
  have upper := pos
  rw [first_zero_eq hp, lt_div_iff₀ (by linarith : 0 < 2+lastLimit)] at upper
  exact ⟨h,rootLimit_le_lastLimit,by linarith,p,hp,lo,first_zero_eq hp,le,
    (div_le_iff₀ (by linarith : 0 < 2+rootLimit)).mpr (by linarith),by norm_num,
    fun _ h => zero h.1 h.2,fun _ h => after_zero pos hp.1.2 h⟩

end Theory.KitaevCut.Wide

#audit_theorem Theory.KitaevCut.Wide.bracket
