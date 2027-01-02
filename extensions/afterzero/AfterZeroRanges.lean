import BulkEdgeIntervals
import CrownTotal
import BalanceBracket

/-! Length-independent error terms on successive coupling intervals. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Theory.KitaevBlock.AfterZero
open Set UnsolvedTargets UnsolvedTargets.Kitaev KitaevLimit KitaevPauli KitaevBound
open KitaevCut KitaevCut.Trial.Crown BulkEdge
noncomputable section

variable {p x E : ℝ} {N : ℕ} [NeZero N]
omit [NeZero N] in
theorem transfer {s u h c k : ℝ} (hn : 4 ≤ N)
    (hs : densityE x ≤ s) (hu : 0 ≤ u) (hsu : s ≤ u^2)
    (hk : 0 ≤ k) (hh : c+k*u ≤ h)
    (he : E < ((N:ℝ)-2)*densityE x + c + k*Real.sqrt (densityE x)) :
    E < ((N:ℝ)-2)*s + h := by
  have hN : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hq := Real.sqrt_le_iff.mpr ⟨hu, hs.trans hsu⟩
  linarith only [he, hh, mul_le_mul_of_nonneg_left hq hk,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (N:ℝ)-2 by linarith only [hN])]

theorem floor_of_zero (hp : p ∈ Icc (0:ℝ) (1/2)) (hz : densityE p = 0) :
    0.46 < p := by
  exact lt_trans (by norm_num) (SpinRise.covered.zero_gt hp.1 hz)

theorem on_early (hp : p ∈ Icc (0:ℝ) (1/2)) (hz : densityE p = 0)
    (hx : x ∈ Icc p 0.464) (hn : 4 ≤ N) (hg : ground N x E) :
    E < ((N:ℝ)-2)*0.0000013129711 + 0.14620917460 := by
  have h₀ : 0.46 ≤ x := (floor_of_zero hp hz).le.trans hx.1
  have h₁ : x ≤ 1/2 := le_trans hx.2 (by norm_num)
  have hd : densityE x ≤ 0.0000013129711 := ((from_zero hp hz).height x ⟨hx.1,h₁⟩).trans (by norm_num)
  exact transfer (u := 0.00114584951019) hn hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (BulkEdge.early ⟨h₀,hx.2⟩ hn hg)

theorem on_middle (hx : x ∈ Icc 0.464 0.467) (hn : 4 ≤ N) (hg : ground N x E) :
    E < ((N:ℝ)-2)*0.0000000019652 + 0.14899587790 := by
  have h₀ : 0.46 ≤ x := le_trans (by norm_num) hx.1
  have h₁ : x ≤ 1/2 := le_trans hx.2 (by norm_num)
  have hd : densityE x ≤ 0.0000000019652 := (records.two.height x ⟨hx.1,h₁⟩).trans (by norm_num)
  exact transfer (u := 0.00004433057636) hn hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (BulkEdge.middle ⟨h₀,hx.2⟩ hn hg)

theorem on_certified (hx : x ∈ Icc 0.467 (100000/212943)) (hn : 4 ≤ N) (hg : ground N x E) :
    E < ((N:ℝ)-2)*0.0000000006783 + 0.15249732415 := by
  have h₀ : 0.46 ≤ x := le_trans (by norm_num) hx.1
  have h₁ : x ≤ 1/2 := le_trans hx.2 (by norm_num)
  have hd : densityE x ≤ 0.0000000006783 := (records.three.height x ⟨hx.1,h₁⟩).trans (by norm_num)
  exact transfer (u := 0.00002604419322) hn hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (BulkEdge.certified ⟨h₀,hx.2⟩ hn hg)

theorem on_target (hx : x ∈ Icc 0.467 0.47) (hn : 4 ≤ N) (hg : ground N x E) :
    E < ((N:ℝ)-2)*0.0000000006783 + 0.15302529906 := by
  have h₀ : 0.46 ≤ x := le_trans (by norm_num) hx.1
  have h₁ : x ≤ 1/2 := le_trans hx.2 (by norm_num)
  have hd : densityE x ≤ 0.0000000006783 := (records.three.height x ⟨hx.1,h₁⟩).trans (by norm_num)
  exact transfer (u := 0.00002604419322) hn hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (BulkEdge.target ⟨h₀,hx.2⟩ hn hg)

theorem on_later (hx : x ∈ Icc 0.47 (8000/16801)) (hn : 4 ≤ N) (hg : ground N x E) :
    E < ((N:ℝ)-2)*0.0000000004322 + 0.16136156716 := by
  have h₀ : 0.46 ≤ x := le_trans (by norm_num) hx.1
  have h₁ : x ≤ 1/2 := le_trans hx.2 (by norm_num)
  have hd : densityE x ≤ 0.0000000004322 := (records.four.height x ⟨hx.1,h₁⟩).trans (by norm_num)
  exact transfer (u := 0.00002078942039) hn hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (BulkEdge.later ⟨h₀,hx.2⟩ hn hg)

theorem on_uniform (hx : x ∈ Icc (8000/16801) (1/2)) (hn : 4 ≤ N) (hg : ground N x E) :
    E < ((N:ℝ)-2)*0.0000000000000 + 0.19381378300 := by
  have h₀ : 0.46 ≤ x := le_trans (by norm_num) hx.1
  have h₁ : x ≤ 1/2 := hx.2
  have hd : densityE x ≤ 0.0000000000000 := by
    rw [Count.Balance.zero hx.1 hx.2]
    norm_num
  exact transfer (u := 0.00000000000000) hn hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (BulkEdge.uniform ⟨h₀,hx.2⟩ hn hg)

end
end Theory.KitaevBlock.AfterZero
