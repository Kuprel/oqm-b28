import VoterRows

/-!
# A return would reverse the comparison at quadratically many entries
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Voter
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Polynomial
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

open PathGap Central Frontier Probe Growth

theorem few_reversals (hd : 4 ≤ d) (hm : 8*d ≤ m)
    (h : 96*d^2*reversals (sizeIndex m) d ≤ steps (sizeIndex m)^2) :
    Calm m d := by
  by_contra hv
  obtain ⟨_,hr⟩ := runs hd hm hv
  exact h.not_gt (row_reversals hd hm hr)

theorem single_of_few (hp : FirstZero p) (hl : 11/24 ≤ p)
    (h : ∀ d : ℕ, 4 ≤ d → ∃ m ≥ 8*d,
      96*d^2*reversals (sizeIndex m) d ≤ steps (sizeIndex m)^2) :
    PathGap.Interval p := by
  apply (ratio_criterion hp hl).mpr
  intro d hd
  obtain ⟨m,hm,hc⟩ := h d hd
  exact ⟨m,hm,few_reversals hd hm hc⟩

theorem return_positions (hp : FirstZero p) (hl : 11/24 ≤ p) (h : ¬ PathGap.Interval p) :
    ∃ d : ℕ, 4 ≤ d ∧ ∀ m ≥ 8*d,
      steps (sizeIndex m)^2 < 96*d^2*reversals (sizeIndex m) d ∧
      ∃ i, 0 < i ∧ i + m/d < extent m ∧
        ∀ j, mark m i ≤ j → j ≤ mark m (i+m/d) →
          steps (sizeIndex m) < 8*d*(late (sizeIndex m) (free (sizeIndex m)) (2*d) (j-2)).card := by
  obtain ⟨d,hd,hf⟩ := return_runs hp hl h
  refine ⟨d,hd,fun m hm => ?_⟩
  obtain ⟨i,hr⟩ := (hf m hm).2
  refine ⟨row_reversals hd hm hr,i,hr.1,hr.2.1,fun j hj ht => ?_⟩
  have ha := row_size m (by omega) hr.1
  have hb := small_mark (show 0 < m by omega) (hr.2.1.le.trans (extent_le m))
  exact row_positions _ (by omega) (by omega) (hr.2.2.1 j hj ht)

end
end Theory.KitaevPauli.Ring.Voter
