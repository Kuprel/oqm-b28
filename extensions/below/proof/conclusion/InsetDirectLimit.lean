import InsetDirectGap

/-!
# Weighted limits for the lower bound and its dual test
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Ends Galerkin Transfer Filter Topology
noncomputable section

variable {r : ℝ} {v z : Series} {L : Series → Series}

theorem gap_limit (hr : 1 < r) (h : Regular r L) (g : Gap r L) (hv : Weighted r v)
    (h0 : v [] = 0) : pair r v v / 16 ≤ pair r (L v) (L v) - (L v []) ^ 2 := by
  have a := cut_limit hv
  have b := a.map hr h
  have c := (tendsto_pi_nhds.mp (b.coefficients hr) []).pow 2
  refine le_of_tendsto_of_tendsto' ((a.pairs a hr).div_const 16) ((b.pairs b hr).sub c) ?_
  intro j
  exact g (cut_short v j) (by simp [cut_word,h0])

theorem cut_pair (r : ℝ) (z : Series) (j : ℕ) :
    pair r z (cut z j) = pair r (cut z j) (cut z j) := by
  apply tsum_congr
  intro w
  simp only [coord,cut_word]
  split <;> simp

theorem cut_step (h : Step z) (j : ℕ) : Step (cut z j) := by
  constructor
  · funext w
    have he := congrFun h.even w
    simp only [grade,cut_word] at he ⊢
    split <;> simp [he]
  · simp [cut_word,h.empty]

theorem clean (r : ℝ) (z : Series) (h : v [] = 0) :
    pair r (mask cutGate z) v = pair r z v := by
  apply tsum_congr
  rintro (_|⟨c,w⟩)
  · simp [coord,h]
  · rfl

theorem remove (hz : Weighted r z) :
    pair r (mask cutGate z) (mask cutGate z) = pair r z z - z [] ^ 2 := by
  have a : Summable (fun w : Word => if w=[] then z [] ^ 2 else 0) :=
    (hasSum_ite_eq _ _).summable
  have e := (pair_summable hz hz).tsum_sub a
  rw [tsum_ite_eq] at e
  unfold pair
  rw [← e]
  apply tsum_congr
  rintro (_|⟨c,w⟩)
  · simp [coord,mask,cutGate,pow_two]
  · simp [coord,mask,cutGate]

theorem by_dual {c : ℝ} (hr : 1 < r) (hz : Weighted r z) (hs : Step z) (hc : 0 ≤ c)
    (h : ∀ {j : ℕ} {w : Series}, Short j w → Step w → pair r z w ≤ c * amp r w) :
    amp r z ≤ c := by
  have a := cut_limit hz
  apply le_of_sq_le_sq _ hc
  rw [← pair_self hz]
  apply le_of_tendsto' (a.pairs a hr)
  intro j
  have e := h (cut_short z j) (cut_step hs j)
  rw [cut_pair,pair_self (a.each j)] at e
  rw [pair_self (a.each j)]
  nlinarith [sq_nonneg (amp r (cut z j) - c)]

end
end Theory.KitaevCut.Inset.Machine.Odd
