import AfterZeroRings
import BulkCriterion

/-! An unconditional bound after any zero and simultaneous restrictions on a putative return. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Theory.KitaevBlock.AfterZero
open Set UnsolvedTargets UnsolvedTargets.Kitaev KitaevLimit KitaevPauli KitaevBound
open KitaevCut KitaevCut.Trial.Crown BulkEdge
noncomputable section

variable {p x E : ℝ} {N : ℕ} [NeZero N]
theorem after {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) (hz : densityE p = 0)
    (hx : x ∈ Icc p (1/2)) (hn : 503 ≤ N) (hg : ground N x E) :
    E/N < 0.00038531567197 ∧
    (x < 1/2 → 0 < E/N) ∧
    (x ≤ 8000/16801 → E/N < 0.00032079877474) ∧
    (x ≤ 0.47 → E/N < 0.00030422592225) ∧
    (x ≤ 100000/212943 → E/N < 0.00030317627034) := by
  refine ⟨through_uniform hp hz hx hn hg, ?_, fun h => through_later hp hz ⟨hx.1,h⟩ hn hg,
    fun h => through_target hp hz ⟨hx.1,h⟩ hn hg,
    fun h => through_certified hp hz ⟨hx.1,h⟩ hn hg⟩
  intro h
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h₀ : 0 < x := lt_trans (by norm_num) ((floor_of_zero hp hz).trans_le hx.1)
  exact div_pos (KitaevPauli.Ring.energy_pos (by omega) ⟨h₀,h⟩ hg) hN

theorem obstruction {K r : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) (hz : densityE p = 0)
    (hx : x ∈ Icc p (1/2)) (he : 0 < densityE x) (hk : 0 ≤ K) (hr : 0 < r) :
    ∃ u v : ℝ, p < u ∧ u < v ∧ v ≤ x ∧ x < 8000/16801 ∧
      ∀ y ∈ Ioo u v, 0 < densityE y ∧ densityE y < r ∧
        Bulk.field y < -(K * Bulk.weight y) ∧
        ∀ (M : ℕ) [NeZero M], 503 ≤ M → ∀ F : ℝ, ground M y F →
          0 < F/M ∧ F/M < 0.00032079877474 := by
  have h₀ : 0 < p := lt_trans (by norm_num) (floor_of_zero hp hz)
  have hl := hx.1.lt_of_ne fun t => he.ne' (t ▸ hz)
  have hs : x < 8000/16801 :=
    lt_of_not_ge fun h => he.ne' (Count.Balance.zero h hx.2)
  obtain ⟨u,v,hu,hv,hw,h⟩ := Bulk.small_return h₀ hl hx.2 hz he hk hr
  refine ⟨u,v,hu,hv,hw,hs,?_⟩
  intro y hy
  obtain ⟨h₁,h₂,h₃⟩ := h y hy
  refine ⟨h₁,h₂,h₃,?_⟩
  intro M _ hM F hF
  have hy₁ := (hy.2.trans_le hw).trans hs
  have hy₂ : y < 1/2 := hy₁.trans (by norm_num)
  have q := after hp hz ⟨(hu.trans hy.1).le,hy₂.le⟩ hM hF
  exact ⟨q.2.1 hy₂,q.2.2.1 hy₁.le⟩

end
end Theory.KitaevBlock.AfterZero
