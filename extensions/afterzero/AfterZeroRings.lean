import AfterZeroRanges

/-! Uniform per-site bounds from any bulk zero up to four specified right endpoints. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Theory.KitaevBlock.AfterZero
open Set UnsolvedTargets UnsolvedTargets.Kitaev KitaevLimit KitaevPauli KitaevBound
open KitaevCut KitaevCut.Trial.Crown BulkEdge
noncomputable section

variable {p x E : ℝ} {N : ℕ} [NeZero N]
theorem before (hp : p ∈ Icc (0:ℝ) (1/2)) (hz : densityE p = 0)
    (hx : x ∈ Icc p 0.467) (hn : 503 ≤ N) (hg : ground N x E) :
    E/N < 0.00029621642638 := by
  rcases le_total x 0.464 with h|h
  · have q := on_early hp hz ⟨hx.1,h⟩ (show 4 ≤ N by omega) hg
    exact upper_503 hn (by norm_num) (by norm_num) q
  · have q := on_middle ⟨h,hx.2⟩ (show 4 ≤ N by omega) hg
    exact upper_503 hn (by norm_num) (by norm_num) q

theorem through_certified (hp : p ∈ Icc (0:ℝ) (1/2)) (hz : densityE p = 0)
    (hx : x ∈ Icc p (100000/212943)) (hn : 503 ≤ N) (hg : ground N x E) :
    E/N < 0.00030317627034 := by
  rcases le_total x 0.467 with he|he
  · exact (before hp hz ⟨hx.1,he⟩ hn hg).trans_le (by norm_num)
  · have q := on_certified ⟨he,hx.2⟩ (show 4 ≤ N by omega) hg
    exact upper_503 hn (by norm_num) (by norm_num) q

theorem through_target (hp : p ∈ Icc (0:ℝ) (1/2)) (hz : densityE p = 0)
    (hx : x ∈ Icc p 0.47) (hn : 503 ≤ N) (hg : ground N x E) :
    E/N < 0.00030422592225 := by
  rcases le_total x 0.467 with he|he
  · exact (before hp hz ⟨hx.1,he⟩ hn hg).trans_le (by norm_num)
  · have q := on_target ⟨he,hx.2⟩ (show 4 ≤ N by omega) hg
    exact upper_503 hn (by norm_num) (by norm_num) q

theorem through_later (hp : p ∈ Icc (0:ℝ) (1/2)) (hz : densityE p = 0)
    (hx : x ∈ Icc p (8000/16801)) (hn : 503 ≤ N) (hg : ground N x E) :
    E/N < 0.00032079877474 := by
  rcases le_total x 0.47 with he|he
  · exact (through_target hp hz ⟨hx.1,he⟩ hn hg).trans_le (by norm_num)
  · have q := on_later ⟨he,hx.2⟩ (show 4 ≤ N by omega) hg
    exact upper_503 hn (by norm_num) (by norm_num) q

theorem through_uniform (hp : p ∈ Icc (0:ℝ) (1/2)) (hz : densityE p = 0)
    (hx : x ∈ Icc p (1/2)) (hn : 503 ≤ N) (hg : ground N x E) :
    E/N < 0.00038531567197 := by
  rcases le_total x (8000/16801) with he|he
  · exact (through_later hp hz ⟨hx.1,he⟩ hn hg).trans_le (by norm_num)
  · have q := on_uniform ⟨he,hx.2⟩ (show 4 ≤ N by omega) hg
    exact upper_503 hn (by norm_num) (by norm_num) q

end
end Theory.KitaevBlock.AfterZero
