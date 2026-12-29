import ArcEnergy
import ArcNoise
import BandBracket
import FrontBracket
/-! The closed interval of zero density and the bound for the limiting first root. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Arc
open Matrix Set KitaevLimit

variable {e α : ℝ}

theorem square (lo : 39/500 ≤ e) (hi : e ≤ 21/250) (n : ℕ) (v : Cube n → ℝ) :
    1/7000 * (v ⬝ᵥ v) ≤ q (D e n) v :=
  Front.Tables.lower (by linarith) hi (energy lo hi) (noise (by linarith) lo hi) n v

theorem limit_lower : 21/250 ≤ rootLimit := by
  apply le_rootLimit_iff.mpr
  intro n
  refine ⟨n, le_rfl, ?_⟩
  intro z hz root
  have le := (firstRoot_least n).2 ⟨hz.1,root⟩
  have start := (Band.limit_lower.trans (rootLimit_lt n).le).trans le
  have h := root_distance hz.1 hz.1 (square (by linarith) hz.2 n) root
  norm_num at h

theorem zero (lo : 250/521 ≤ α) (hi : α ≤ 1/2) : densityE α = 0 := by
  have r := limit_lower
  apply density_zero_root_interval _ hi
  rw [div_le_iff₀ (by linarith : 0 < 2+rootLimit)]
  linarith only [lo, mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ α)]

theorem bracket :
    21/250 ≤ rootLimit ∧ rootLimit ≤ lastLimit ∧ lastLimit < 798/4601 ∧
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p ∧
      0.4601 + 2/10^28 < p ∧ p = 1/(2+lastLimit) ∧
      p ≤ 1/(2+rootLimit) ∧ 1/(2+rootLimit) ≤ 250/521 ∧ 250/521 < (0.479847:ℝ) ∧
      (∀ α ∈ Icc (250/521) (1/2 : ℝ), densityE α = 0) ∧
      (∀ α ∈ Icc p (1/2 : ℝ), densityE α < 10584088641/47963588177282) := by
  obtain ⟨_,_,last,p,hp,lo,eq,le,_⟩ := Band.bracket
  have h := limit_lower
  exact ⟨h,rootLimit_le_lastLimit,last,p,hp,lo,eq,le,
    (div_le_iff₀ (by linarith : 0 < 2+rootLimit)).mpr (by linarith),by norm_num,
    fun _ t => zero t.1 t.2,fun _ t => Front.after_zero (by linarith) hp.1.2 t⟩

end Theory.KitaevCut.Count.Arc

#audit_theorem Theory.KitaevCut.Count.Arc.betweenW
#audit_theorem Theory.KitaevCut.Count.Arc.betweenN
#audit_theorem Theory.KitaevCut.Count.Arc.betweenP
#audit_theorem Theory.KitaevCut.Count.Arc.square
#audit_theorem Theory.KitaevCut.Count.Arc.limit_lower
#audit_theorem Theory.KitaevCut.Count.Arc.zero
#audit_theorem Theory.KitaevCut.Count.Arc.bracket
