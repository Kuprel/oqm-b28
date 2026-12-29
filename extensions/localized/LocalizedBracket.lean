import LocalizedNodes
import LocalizedTables
import FieldBracket

/-! The new zero-density interval for every coupling from 500/1047 through 1/2. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Localized
open Matrix Set KitaevLimit

variable {e α : ℝ}

theorem square (lo : 23/250 ≤ e) (hi : e ≤ 47/500) (n : ℕ) (v : Cube n → ℝ) :
    1/7000 * (v ⬝ᵥ v) ≤ q (D e n) v :=
  Tables.lower (by linarith) hi (energy lo hi) (noise (by linarith) lo hi) n v

theorem limit_lower : 47/500 ≤ rootLimit := by
  apply le_rootLimit_iff.mpr
  intro n
  refine ⟨n, le_rfl, ?_⟩
  intro z hz root
  have le := (firstRoot_least n).2 ⟨hz.1,root⟩
  have start := (Field.limit_lower.trans (rootLimit_lt n).le).trans le
  have h := root_distance hz.1 hz.1 (square (by linarith) hz.2 n) root
  norm_num at h

theorem zero (lo : 500/1047 ≤ α) (hi : α ≤ 1/2) : densityE α = 0 := by
  have r := limit_lower
  apply density_zero_root_interval _ hi
  rw [div_le_iff₀ (by linarith : 0 < 2+rootLimit)]
  linarith only [lo, mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ α)]

theorem root_exclusion {n : ℕ} (he : 0 < e) (h : (D e n).det = 0) :
    1/7000 ≤ ((n:ℝ)+1)*(e-47/500)^2 :=
  root_distance (by norm_num : (0:ℝ) < 47/500) he (square (by norm_num) le_rfl n) h

theorem bracket :
    47/500 ≤ rootLimit ∧ rootLimit ≤ lastLimit ∧ lastLimit < 798/4601 ∧
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p ∧
      0.4601 + 2/10^28 < p ∧ p = 1/(2+lastLimit) ∧
      p ≤ 1/(2+rootLimit) ∧ 1/(2+rootLimit) ≤ 500/1047 ∧ 500/1047 < (0.477555:ℝ) ∧
      ∀ α ∈ Icc (500/1047) (1/2 : ℝ), densityE α = 0 := by
  obtain ⟨_,_,last,p,hp,lo,eq,le,_⟩ := Field.bracket
  have h := limit_lower
  exact ⟨h,rootLimit_le_lastLimit,last,p,hp,lo,eq,le,
    (div_le_iff₀ (by linarith : 0 < 2+rootLimit)).mpr (by linarith),by norm_num,
    fun _ t => zero t.1 t.2⟩

end Theory.KitaevCut.Count.Localized

#audit_theorem Theory.KitaevCut.Zone.slope
#audit_theorem Theory.KitaevCut.Zone.chord
#audit_theorem Theory.KitaevCut.Zone.sn_mono
#audit_theorem Theory.KitaevCut.Count.Localized.betweenW
#audit_theorem Theory.KitaevCut.Count.Localized.betweenG
#audit_theorem Theory.KitaevCut.Count.Localized.betweenN
#audit_theorem Theory.KitaevCut.Count.Localized.betweenP
#audit_theorem Theory.KitaevCut.Count.Localized.square
#audit_theorem Theory.KitaevCut.Count.Localized.limit_lower
#audit_theorem Theory.KitaevCut.Count.Localized.zero
#audit_theorem Theory.KitaevCut.Count.Localized.root_exclusion
#audit_theorem Theory.KitaevCut.Count.Localized.bracket
