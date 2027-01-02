import HundredNodes
import HundredTables
import Interval98Bracket

/-! The new zero-density interval for every coupling from 10/21 through 1/2. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Hundred
open Matrix Set KitaevLimit

variable {e α : ℝ}

theorem square (lo : 49/500 ≤ e) (hi : e ≤ 1/10) (n : ℕ) (v : Cube n → ℝ) :
    1/4200 * (v ⬝ᵥ v) ≤ q (D e n) v := by
  obtain ⟨t, t0, t1, rfl⟩ := Lift.weight (by norm_num : (49:ℝ)/500 < 1/10) lo hi
  have he : 0 < coupling t := by unfold coupling; linarith
  exact Tables.lower t0 t1 he hi (energy t0 t1 he) (noise t0 t1 he) n v

theorem limit_lower : 1/10 ≤ rootLimit := by
  apply le_rootLimit_iff.mpr
  intro n
  refine ⟨n, le_rfl, ?_⟩
  intro z hz root
  have le := (firstRoot_least n).2 ⟨hz.1,root⟩
  have start := (Interval98.limit_lower.trans (rootLimit_lt n).le).trans le
  have h := root_distance hz.1 hz.1 (square (by linarith) hz.2 n) root
  norm_num at h

theorem zero (lo : 10/21 ≤ α) (hi : α ≤ 1/2) : densityE α = 0 := by
  have r := limit_lower
  apply density_zero_root_interval _ hi
  rw [div_le_iff₀ (by linarith : 0 < 2+rootLimit)]
  linarith only [lo, mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ α)]

theorem root_exclusion {n : ℕ} (he : 0 < e) (h : (D e n).det = 0) :
    1/4200 ≤ ((n:ℝ)+1)*(e-1/10)^2 :=
  root_distance (by norm_num : (0:ℝ) < 1/10) he (square (by norm_num) le_rfl n) h

theorem bracket :
    1/10 ≤ rootLimit ∧ rootLimit ≤ lastLimit ∧ lastLimit < 798/4601 ∧
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p ∧
      0.4601 + 2/10^28 < p ∧ p = 1/(2+lastLimit) ∧
      p ≤ 1/(2+rootLimit) ∧ 1/(2+rootLimit) ≤ 10/21 ∧ 10/21 < (0.47619048:ℝ) ∧
      ∀ α ∈ Icc (10/21) (1/2 : ℝ), densityE α = 0 := by
  obtain ⟨_,_,last,p,hp,lo,eq,le,_⟩ := Interval98.bracket
  have h := limit_lower
  exact ⟨h,rootLimit_le_lastLimit,last,p,hp,lo,eq,le,
    (div_le_iff₀ (by linarith : 0 < 2+rootLimit)).mpr (by linarith),by norm_num,
    fun _ t => zero t.1 t.2⟩

end Theory.KitaevCut.Count.Hundred

#audit_theorem Theory.KitaevCut.Window.Dual.cut_reward
#audit_theorem Theory.KitaevCut.Window.Dual.read_tagged
#audit_theorem Theory.KitaevCut.Window.Dual.fixed_twist
#audit_theorem Theory.KitaevCut.Window.Dual.paid_noise
#audit_theorem Theory.KitaevCut.Form.paid_cut
#audit_theorem Theory.KitaevCut.Window.paid_pair
#audit_theorem Theory.KitaevCut.Window.sweep_first
#audit_theorem Theory.KitaevCut.Window.sweep_short
#audit_theorem Theory.KitaevCut.Count.Hundred.betweenW
#audit_theorem Theory.KitaevCut.Count.Hundred.betweenG
#audit_theorem Theory.KitaevCut.Count.Hundred.betweenN
#audit_theorem Theory.KitaevCut.Count.Hundred.betweenP
#audit_theorem Theory.KitaevCut.Count.Hundred.knot_lower
#audit_theorem Theory.KitaevCut.Count.Hundred.cell_lower
#audit_theorem Theory.KitaevCut.Count.Hundred.bound
#audit_theorem Theory.KitaevCut.Count.Hundred.pairs
#audit_theorem Theory.KitaevCut.Zone.Fine.level
#audit_theorem Theory.KitaevCut.Count.Hundred.chain_lower
#audit_theorem Theory.KitaevCut.Count.Hundred.square
#audit_theorem Theory.KitaevCut.Count.Hundred.limit_lower
#audit_theorem Theory.KitaevCut.Count.Hundred.zero
#audit_theorem Theory.KitaevCut.Count.Hundred.root_exclusion
#audit_theorem Theory.KitaevCut.Count.Hundred.bracket
