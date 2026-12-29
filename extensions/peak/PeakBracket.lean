import PeakNodes
import PeakTables
import ArcBracket

/-! The new zero-density interval for every coupling from 100/209 through 1/2. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Peak
open Matrix Set KitaevLimit

variable {e α : ℝ}

theorem square (lo : 21/250 ≤ e) (hi : e ≤ 9/100) (n : ℕ) (v : Cube n → ℝ) :
    1/7000 * (v ⬝ᵥ v) ≤ q (D e n) v :=
  Tables.lower (by linarith) hi (energy lo hi) (noise (by linarith) lo hi) n v

theorem limit_lower : 9/100 ≤ rootLimit := by
  apply le_rootLimit_iff.mpr
  intro n
  refine ⟨n, le_rfl, ?_⟩
  intro z hz root
  have le := (firstRoot_least n).2 ⟨hz.1,root⟩
  have start := (Arc.limit_lower.trans (rootLimit_lt n).le).trans le
  have h := root_distance hz.1 hz.1 (square (by linarith) hz.2 n) root
  norm_num at h

theorem zero (lo : 100/209 ≤ α) (hi : α ≤ 1/2) : densityE α = 0 := by
  have r := limit_lower
  apply density_zero_root_interval _ hi
  rw [div_le_iff₀ (by linarith : 0 < 2+rootLimit)]
  linarith only [lo, mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ α)]

theorem root_exclusion {n : ℕ} (he : 0 < e) (h : (D e n).det = 0) :
    1/7000 ≤ ((n:ℝ)+1)*(e-9/100)^2 :=
  root_distance (by norm_num : (0:ℝ) < 9/100) he (square (by norm_num) le_rfl n) h

theorem bracket :
    9/100 ≤ rootLimit ∧ rootLimit ≤ lastLimit ∧ lastLimit < 798/4601 ∧
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p ∧
      0.4601 + 2/10^28 < p ∧ p = 1/(2+lastLimit) ∧
      p ≤ 1/(2+rootLimit) ∧ 1/(2+rootLimit) ≤ 100/209 ∧ 100/209 < (0.478469:ℝ) ∧
      ∀ α ∈ Icc (100/209) (1/2 : ℝ), densityE α = 0 := by
  obtain ⟨_,_,last,p,hp,lo,eq,le,_⟩ := Arc.bracket
  have h := limit_lower
  exact ⟨h,rootLimit_le_lastLimit,last,p,hp,lo,eq,le,
    (div_le_iff₀ (by linarith : 0 < 2+rootLimit)).mpr (by linarith),by norm_num,
    fun _ t => zero t.1 t.2⟩

end Theory.KitaevCut.Count.Peak

#audit_theorem Theory.KitaevCut.Window.gate_weight
#audit_theorem Theory.KitaevCut.Count.Peak.betweenW
#audit_theorem Theory.KitaevCut.Count.Peak.betweenG
#audit_theorem Theory.KitaevCut.Count.Peak.betweenN
#audit_theorem Theory.KitaevCut.Count.Peak.betweenP
#audit_theorem Theory.KitaevCut.Count.Peak.square
#audit_theorem Theory.KitaevCut.Count.Peak.limit_lower
#audit_theorem Theory.KitaevCut.Count.Peak.zero
#audit_theorem Theory.KitaevCut.Count.Peak.root_exclusion
#audit_theorem Theory.KitaevCut.Count.Peak.bracket
