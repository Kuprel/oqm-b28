import BandNodes
import BandTables
import CreditBracket

/-! The closed interval of zero density and the bound for the limiting first root. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Band
open Matrix Set KitaevLimit

variable {e α : ℝ}

theorem square (lo : 71/1000 ≤ e) (hi : e ≤ 39/500) (n : ℕ) (v : Cube n → ℝ) :
    1/500 * (v ⬝ᵥ v) ≤ q (D e n) v :=
  Tables.lower (by linarith) hi (energy lo hi) (noise (by linarith) lo hi) n v

theorem limit_lower : 39/500 ≤ rootLimit := by
  apply le_rootLimit_iff.mpr
  intro n
  refine ⟨n, le_rfl, ?_⟩
  intro z hz root
  have le := (firstRoot_least n).2 ⟨hz.1,root⟩
  have start := (Lift.limit_lower.trans (rootLimit_lt n).le).trans le
  have h := root_distance hz.1 hz.1 (square (by linarith) hz.2 n) root
  norm_num at h

theorem zero (lo : 500/1039 ≤ α) (hi : α ≤ 1/2) : densityE α = 0 := by
  have r := limit_lower
  apply density_zero_root_interval _ hi
  rw [div_le_iff₀ (by linarith : 0 < 2+rootLimit)]
  linarith only [lo, mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ α)]

theorem bracket :
    39/500 ≤ rootLimit ∧ rootLimit ≤ lastLimit ∧ lastLimit < 798/4601 ∧
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p ∧
      0.4601 + 2/10^28 < p ∧ p = 1/(2+lastLimit) ∧
      p ≤ 1/(2+rootLimit) ∧ 1/(2+rootLimit) ≤ 500/1039 ∧ 500/1039 < (0.481232:ℝ) ∧
      (∀ α ∈ Icc (500/1039) (1/2 : ℝ), densityE α = 0) ∧
      (∀ α ∈ Icc p (1/2 : ℝ), densityE α < 48207032721/191313974065442) := by
  obtain ⟨_,_,last,p,hp,lo,eq,le,_⟩ := Lift.bracket
  have h := limit_lower
  exact ⟨h,rootLimit_le_lastLimit,last,p,hp,lo,eq,le,
    (div_le_iff₀ (by linarith : 0 < 2+rootLimit)).mpr (by linarith),by norm_num,
    fun _ t => zero t.1 t.2,fun _ t => Credit.after_zero (by linarith) hp.1.2 t⟩

end Theory.KitaevCut.Count.Band

#audit_theorem Theory.KitaevCut.Count.Band.betweenW
#audit_theorem Theory.KitaevCut.Count.Band.betweenN
#audit_theorem Theory.KitaevCut.Count.Band.betweenP
#audit_theorem Theory.KitaevCut.Count.Band.square
#audit_theorem Theory.KitaevCut.Count.Band.limit_lower
#audit_theorem Theory.KitaevCut.Count.Band.zero
#audit_theorem Theory.KitaevCut.Count.Band.bracket
