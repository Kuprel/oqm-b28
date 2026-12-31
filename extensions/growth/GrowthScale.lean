import GrowthScore

/-!
# Finite bounds for the normalized log counts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Growth
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Probe Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

theorem height_pass (hj : j ≤ steps n) (h : High n j) :
    -32*((n+3:ℕ):ℝ) ≤ height n (steps n) j := by
  have h2 : 0 < ((2*steps n).choose j:ℝ) :=
    by exact_mod_cast Nat.choose_pos (show j ≤ 2*steps n by omega)
  have hb : (1:ℝ) ≤ (2:ℝ)^(32*(n+3))*level n (steps n) j := by
    rw [level,paths,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show (n+3)^steps n * (2*steps n).choose j ≤
      2^(32*(n+3))*count n (steps n) j from h)
  have ht := Real.log_le_log zero_lt_one hb
  rw [log_one,log_mul (by positivity) (level_pos n hj).ne',Real.log_pow] at ht
  rw [height]
  push_cast at ht ⊢
  linarith only [ht,mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (show (0:ℝ) ≤ 32*((n:ℝ)+3) by positivity)]

theorem scaled_eq (hj : j ≤ steps n) (x : ℝ) :
    level n (steps n) j * prob (trials n) j x = scaled n j x := by
  have h2 : 0 < ((2*steps n).choose j:ℝ) :=
    by exact_mod_cast Nat.choose_pos (show j ≤ 2*steps n by omega)
  rw [level,prob,scaled,paths,trials]
  field_simp

theorem height_mode (hx : x ∈ Ioo (0:ℝ) 1) (hj : j ≤ steps n)
    (h : Mode (trials n) j x) :
    height n (steps n) j ≤ 3*((n+3:ℕ):ℝ) + steps n * (root ((1-x)/2) n-1) := by
  have ha : (1-x)/2 ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hp := h.lower (Ioo_subset_Ico_self hx)
  have hq : ((trials n:ℝ)+1) ≤ (4:ℝ)^(n+3) := by exact_mod_cast trial_bound n
  have hm := (term_le_mass (Ioo_subset_Ioc_self ha) hj).trans (mass_bounds ha n _).2
  have hv : root ((1-x)/2) n ≤ exp (root ((1-x)/2) n-1) := by
    simpa only [sub_add_cancel] using add_one_le_exp (root ((1-x)/2) n-1)
  have he := pow_le_pow_left₀ (root_nonneg ha n) hv (steps n)
  rw [← exp_natCast_mul] at he
  have ht := mul_le_mul_of_nonneg_left hp (level_pos n hj).le
  rw [mul_one,mul_left_comm,scaled_eq hj,scaled_term] at ht
  have hh := ht.trans (mul_le_mul hq (hm.trans
    (mul_le_mul_of_nonneg_left he (by positivity)))
    (term_nonneg (Ioo_subset_Icc_self ha) _ _) (by positivity))
  rw [← mul_assoc,← mul_pow,show (4:ℝ)*2 = 2^3 by norm_num,← pow_mul] at hh
  have hu := Real.log_le_log (level_pos n hj) hh
  rw [log_mul (by positivity) (exp_pos _).ne',Real.log_pow,log_exp] at hu
  rw [height]
  push_cast at hu ⊢
  linarith only [hu,mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (show (0:ℝ) ≤ 3*((n:ℝ)+3) by positivity)]

theorem height_cap (hj : 0 < j) (hb : j ≤ steps n) :
    height n (steps n) j ≤ 3*((n+3:ℕ):ℝ) := by
  let x := (j:ℝ)/((trials n:ℝ)+1)
  have hl : j ≤ trials n := by rw [trials]; omega
  have he : (trials n+1:ℝ)*x = j := mul_div_cancel₀ _ (by positivity)
  have hx : x ∈ Ioo (0:ℝ) 1 := by
    refine ⟨by unfold x; positivity,(div_lt_one (by positivity)).mpr ?_⟩
    exact lt_of_le_of_lt (by exact_mod_cast hl : (j:ℝ) ≤ trials n) (by linarith)
  have ha : (1-x)/2 ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hm : Mode (trials n) j x := ⟨hl,he.ge,by linarith⟩
  exact (height_mode hx hb hm).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (root_le_one ha _))))

theorem height_energy (n : ℕ) (hx : x ∈ Ioc (0:ℝ) (1/12)) :
    height n (steps n) (focus n x) + 2*steps n*densityE ((1-x)/2) ≤
      5*((n+3:ℕ):ℝ) := by
  have hc := Ioc_subset_Icc_self hx
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  have ha : (1-x)/2 ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith [hi.2],by linarith [hi.1]⟩
  have hm := height_mode hi (index_lt n hc).le (index_mode n hc)
  have he : (steps n:ℝ)*(root ((1-x)/2) n-1) = -2*((n+3:ℕ):ℝ)*ringE ((1-x)/2) n := by
    rw [root,steps,Nat.cast_pow]
    field_simp
    ring
  rw [he] at hm
  have hb := (abs_le.mp (Theory.KitaevPauli.ring_error (Ioo_subset_Icc_self ha) n)).1
  have ht : sqrt 2 ≤ 3/2 := by
    nlinarith only [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hw := mul_le_mul ht ha.2.le ha.1.le (by norm_num : (0:ℝ) ≤ 3/2)
  rw [steps,Nat.cast_pow]
  rw [steps] at hm
  linarith only [hm,mul_le_mul_of_nonneg_left (show ((n+3:ℕ):ℝ)*densityE ((1-x)/2)
    - ringE ((1-x)/2) n ≤ 1 by linarith only [hw,hb]) (by positivity : 0 ≤ ((n+3:ℕ):ℝ))]

end
end Theory.KitaevPauli.Ring.Growth
