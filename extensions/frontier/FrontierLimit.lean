import FrontierBounds

/-!
# The last pass converges to the first zero
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Frontier
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

theorem small_on_pass (he : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ j ∈ accepted n, densityE (point n j) < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (13/ε)
  refine ⟨m,fun n hn j hj => ?_⟩
  have hw : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show m ≤ n+3 by omega)
  have ht := (test_of_pass hj).bound (point_mem (in_accepted.mp hj).1)
  exact lt_of_mul_lt_mul_left (ht.trans ((div_lt_iff₀ he).mp (hm.trans_le hw))) (by positivity)

theorem pass_lower (hp : FirstZero p) (he : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ j ∈ accepted n, p-ε < point n j := by
  by_cases ha : p-ε < 11/24
  · exact ⟨0,fun n _ j hj => ha.trans_le (point_mem (in_accepted.mp hj).1).1⟩
  have hi : Icc (11/24:ℝ) (p-ε) ⊆ Icc 0 (1/2) :=
    Icc_subset_Icc (by norm_num) (by linarith [hp.1.1.2])
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (le_of_not_gt ha)) (KitaevLimit.density_continuous.mono hi)
  have hd : 0 < densityE x := by
    apply lt_of_le_of_ne (density_nonneg (hi hx))
    intro h
    have hle : p ≤ x := hp.2 ⟨hi hx,h.symm⟩
    linarith [hx.2]
  obtain ⟨m,hm⟩ := small_on_pass hd
  refine ⟨m,fun n hn j hj => ?_⟩
  by_contra! hl
  exact (hm n hn j hj).not_ge (hmin (show point n j ∈ Icc (11/24:ℝ) (p-ε) from
    ⟨(point_mem (in_accepted.mp hj).1).1,hl⟩))

theorem firstBound_limit (hp : FirstZero p) (hl : 11/24 ≤ p) :
    Tendsto firstBound atTop (nhds p) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨m,hm⟩ := pass_lower hp (half_pos he)
  obtain ⟨k,hk⟩ := grid_small (half_pos he)
  refine ⟨max m k,fun n hn => ?_⟩
  have h1 := hm n ((le_max_left _ _).trans hn) _ (lastPass_mem n)
  have h2 := hk n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr (firstBound_lt hp hl n)),firstBound,point_step]
  linarith only [h1,h2]

theorem difference_limit (hp : FirstZero p) (hl : 11/24 < p) :
    Tendsto (fun n => finalBound n - firstBound n) atTop (nhds (finalPoint-p)) :=
  (finalBound_limit (hl.trans_le (first_le_final hp))).sub (firstBound_limit hp hl.le)

end
end Theory.KitaevPauli.Ring.Frontier
