import PathGapScore

/-!
# A uniform bound on the energy at every selected centre

The constants do not use a numerical upper or lower bound on the
location of the transition.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.PathGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l rN : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem small_energy (ha : α ∈ Ioo (0:ℝ) (1/2)) (h : Pass α n) :
    2*ringE α n < 3 := by
  have hr := root_nonneg ha n
  have ht := h.trans (mass_bounds ha n _).2
  rw [sq (n+3),pow_mul,← mul_pow] at ht
  have hl : 1/8 ≤ 2*root α n ^ (n+3) := (pow_le_pow_iff_left₀
    (by norm_num) (by positivity) (show n+3 ≠ 0 by omega)).mp ht
  have huv : root α n ≤ exp (root α n-1) := by
    simpa only [sub_add_cancel] using add_one_le_exp (root α n-1)
  have he := pow_le_pow_left₀ hr huv (n+3)
  rw [← exp_natCast_mul, show ((n+3:ℕ):ℝ)*(root α n-1) = -(2*ringE α n) by
      rw [root]; field_simp; ring, exp_neg] at he
  have hb : exp (2*ringE α n) ≤ 16 := by
    rw [inv_eq_one_div] at he
    have hh := (le_div_iff₀ (exp_pos _)).mp he
    nlinarith only [hh, mul_le_mul_of_nonneg_right hl (exp_nonneg (2*ringE α n))]
  exact exp_lt_exp.mp (hb.trans_lt exp_three)

theorem Selected.domain (h : Selected n j) : center n j ∈ Icc (0:ℝ) (1/2) :=
  ⟨by linarith [(center_mem h.1).1],(center_mem h.1).2⟩

theorem Selected.density (h : Selected n j) :
    ((n+3:ℕ):ℝ)*densityE (center n j) < 9/4 := by
  by_cases hz : j = 0
  · rw [hz,center_zero,density_half]
    norm_num
  have he := small_energy (center_interior h.1 hz) h.pass
  have hb := (abs_le.mp (Theory.KitaevPauli.ring_error h.domain n)).1
  have ht : sqrt 2 ≤ 3/2 := by
    nlinarith only [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hw := mul_le_mul ht h.domain.2 h.domain.1 (by norm_num : (0:ℝ) ≤ 3/2)
  linarith only [he,hb,hw]

theorem eventually_near (ha : α ∈ Ioc (0:ℝ) (1/2)) (hz : densityE α = 0)
    (he : 0 < ε) : ∃ m : ℕ, ∀ n ≥ m, ∃ j, Selected n j ∧ |α-center n j| < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (3/(16*ε^2))
  refine ⟨m,fun n hn => ?_⟩
  obtain ⟨j,hj,h⟩ := cover ha hz n
  have hl : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show m ≤ n+3 by omega)
  have hh := (div_lt_iff₀ (by positivity : 0 < 16*ε^2)).mp (hm.trans_le hl)
  refine ⟨j,hj,?_⟩
  apply (sq_lt_sq₀ (abs_nonneg _) he.le).mp
  rw [sq_abs]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 16*((n+3:ℕ):ℝ))
  linarith only [h,hh]

theorem small_at_centers (he : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ j, Selected n j → densityE (center n j) < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((9/4)/ε)
  refine ⟨m,fun n hn j hj => ?_⟩
  have hl : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show m ≤ n+3 by omega)
  have hh := (div_lt_iff₀ he).mp (hm.trans_le hl)
  exact lt_of_mul_lt_mul_left (hj.density.trans hh) (by positivity)

theorem zero_of_approximation (ha : α ∈ Icc (0:ℝ) (1/2))
    (h : ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
      ∃ n ≥ m, ∃ j, Selected n j ∧ |α-center n j| < ε) : densityE α = 0 := by
  by_contra hn
  have hd := (density_nonneg ha).lt_of_ne (Ne.symm hn)
  have h2 := half_pos hd
  obtain ⟨δ,hδ,ht⟩ := (Metric.continuousWithinAt_iff.mp (KitaevLimit.density_continuous α ha)) _ h2
  obtain ⟨m,hm⟩ := small_at_centers h2
  obtain ⟨n,hl,j,hj,he⟩ := h δ hδ m
  have hh := ht hj.domain (by rwa [Real.dist_eq,abs_sub_comm])
  rw [Real.dist_eq,abs_lt] at hh
  linarith only [hm n hl j hj,hh.1]

end
end Theory.KitaevPauli.Ring.PathGap
