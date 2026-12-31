import FrontierSift
import FrontierFinal

/-!
# Finite lower bounds on both transition points
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Frontier
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

/-- Open lower end of the last passing cell. -/
def firstBound (n : ℕ) := point n (lastPass n + 1)

/-- Upper end of the first failing cell, or a point below the window. -/
def finalBound (n : ℕ) := point n (firstFail n)

theorem bounds_order (n : ℕ) : firstBound n ≤ finalBound n :=
  (point_anti n).antitone (ends_order n)

theorem firstBound_lt (hp : FirstZero p) (hl : 11/24 ≤ p) (n : ℕ) :
    firstBound n < p := by
  have hh := pass_le (pass_of_zero ⟨hl,hp.1.1.2⟩ hp.1.2 n)
  exact ((point_anti n).antitone (Nat.succ_le_succ hh)).trans_lt (cell hp.1.1.2 n).1

theorem firstFail_le (n : ℕ) : firstFail n ≤ ceilingIndex n + 1 :=
  fail_le (in_rejected.mpr (.inl rfl))

theorem finalBound_lt (hl : 11/24 ≤ finalPoint) (n : ℕ) : finalBound n < finalPoint := by
  rcases in_rejected.mp (firstFail_mem n) with h|h
  · rw [finalBound,h,ceilingIndex_eq]
    exact (cell (by norm_num : (11/24:ℝ) ≤ 1/2) n).1.trans_le hl
  · have hs := positive_of_fail (firstFail_mem n) h.1
    exact lt_of_not_ge fun he => hs.ne' (final_interval _ ⟨he,point_le_half _ _⟩)

theorem failure_bound (ha : α ∈ Icc (11/24:ℝ) (1/2)) (h : ¬ Test n α) :
    α ≤ finalBound n :=
  (cell ha.2 n).2.trans ((point_anti n).antitone (fail_le (fail_of_test ha.1 h)))

theorem eventual_failure (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hp : 0 < densityE α) :
    ∃ m : ℕ, ∀ n ≥ m, ¬ Test n α := by
  obtain ⟨m,hm⟩ := exists_nat_gt (13/densityE α)
  refine ⟨m,fun n hn ht => ?_⟩
  have hw : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show m ≤ n+3 by omega)
  exact (ht.bound ha).not_ge ((div_lt_iff₀ hp).mp (hm.trans_le hw)).le

theorem finalBound_limit (hl : 11/24 < finalPoint) :
    Tendsto finalBound atTop (nhds finalPoint) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨x,hx,h⟩ := near_finalPoint (max_lt hl (show finalPoint-ε < finalPoint by linarith))
  have ha : x ∈ Icc (11/24:ℝ) (1/2) := ⟨(max_lt_iff.mp h).1.le,hx.1.2⟩
  obtain ⟨m,hm⟩ := eventual_failure ha hx.2
  refine ⟨m,fun n hn => ?_⟩
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr (finalBound_lt hl.le n))]
  linarith only [(max_lt_iff.mp h).2,failure_bound ha (hm n hn)]

end
end Theory.KitaevPauli.Ring.Frontier
