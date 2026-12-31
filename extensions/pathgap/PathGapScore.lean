import PathGapSize

/-!
# The count test at the centre of each monomial

The definition uses only natural numbers. The equivalent real inequality
is used to compare the tests at different couplings.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.PathGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l rN : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def Selected (n j : ℕ) : Prop := j ≤ steps n ∧
  (n+3)^(steps n) * (trials n)^(trials n) ≤
    8^(n+3) * count n (steps n) j * j^j * (trials n-j)^(trials n-j)

theorem term_value (hj : j ≤ steps n) :
    term n j (center n j) = ((count n (steps n) j:ℝ) * (j:ℝ)^j *
      ((trials n-j:ℕ):ℝ)^(trials n-j)) /
      (((n+3:ℕ):ℝ)^(steps n) * (trials n:ℝ)^(trials n)) := by
  have hl := trials_ge hj
  have ht : (0:ℝ) < trials n := by exact_mod_cast trials_pos n
  have h1 : 1-2*center n j = fraction n j := by unfold center; ring
  have h2 : 1-fraction n j = ((trials n-j:ℕ):ℝ)/trials n := by
    rw [Nat.cast_sub hl,fraction]
    field_simp
  rw [term,profile,h1,h2,fraction,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,
    ← pow_add, Nat.add_sub_of_le hl,mul_assoc (count n (steps n) j:ℝ)]

theorem selected_iff (n j : ℕ) : Selected n j ↔ j ≤ steps n ∧
    (1/8:ℝ)^(n+3) ≤ term n j (center n j) := by
  unfold Selected
  refine and_congr_right fun hj => ?_
  have ht : (0:ℝ) < trials n := by exact_mod_cast trials_pos n
  rw [term_value hj, div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, mul_comm _ ((8:ℝ)^(n+3))]
  simp only [← mul_assoc]
  norm_cast

theorem Selected.pass (h : Selected n j) : Pass (center n j) n := by
  obtain ⟨hj,he⟩ := (selected_iff n j).mp h
  have hc := center_mem hj
  exact he.trans (term_le_mass (show center n j ∈ Ioc (0:ℝ) (1/2) from
    ⟨by linarith [hc.1],hc.2⟩) hj)

theorem select_large (ha : α ∈ Icc (0:ℝ) (1/2)) (hj : j ≤ steps n)
    (he : (1/8:ℝ)^(n+3) ≤ term n j α) : Selected n j := by
  apply (selected_iff n j).mpr
  have h := term_peak ha hj
  exact ⟨hj,he.trans ((le_mul_of_one_le_right (term_nonneg ha n j)
    (one_le_exp (by positivity))).trans h)⟩

theorem exp_three : (16:ℝ) < exp 3 := by
  have he : exp 3 = exp 1 ^ 3 := by
    rw [← exp_natCast_mul]
    norm_num
  rw [he]
  exact (show (16:ℝ) < (2.7:ℝ)^3 by norm_num).trans
    (pow_lt_pow_left₀ (show (2.7:ℝ) < exp 1 by linarith [exp_one_gt_d9])
      (by norm_num) (by norm_num))

theorem near_large (ha : α ∈ Icc (0:ℝ) (1/2)) (hj : j ≤ steps n)
    (he : (1/8:ℝ)^(n+3) ≤ term n j α) :
    16*((n+3:ℕ):ℝ) * (α-center n j)^2 < 3 := by
  have hc := center_mem hj
  have hu := (term_peak ha hj).trans
    (term_upper (show center n j ∈ Ioc (0:ℝ) (1/2) from ⟨by linarith [hc.1],hc.2⟩) hj)
  have hb := (mul_le_mul_of_nonneg_right he (exp_nonneg _)).trans hu
  rw [div_pow,one_pow,one_div,mul_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← mul_pow,show (2:ℝ)*8 = 16 by norm_num] at hb
  have hh := hb.trans_lt (pow_lt_pow_left₀ exp_three (by norm_num)
    (show n+3 ≠ 0 by omega))
  rw [← exp_natCast_mul,exp_lt_exp] at hh
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ ((n+3:ℕ):ℝ) by positivity)
  linarith only [hh]

theorem cover (ha : α ∈ Ioc (0:ℝ) (1/2)) (hz : densityE α = 0) (n : ℕ) :
    ∃ j, Selected n j ∧ 16*((n+3:ℕ):ℝ)*(α-center n j)^2 < 3 := by
  obtain ⟨j,hj,he⟩ := large_term ha hz n
  have hh := Ioc_subset_Icc_self ha
  exact ⟨j,select_large hh hj he,near_large hh hj he⟩

end
end Theory.KitaevPauli.Ring.PathGap
