import RenewalInverse

/-!
# A scalar majorant for Newton corrections

The four initial transitions are rational checks. The remaining bounds
follow by geometric decay. The majorant applies to both the center and
the closed interval.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Newton
open Filter Topology Finset
noncomputable section

def x : ℕ → ℝ
  | 0 => 0.31
  | 1 => 0.117
  | 2 => 0.030
  | 3 => 0.0026
  | n+4 => 0.000022 * (1/2)^n

def total (j : ℕ) : ℝ := ∑ i ∈ range j, x i

def factor (j : ℕ) : ℝ := 1 - (1/2 : ℝ)^(j+2)

def loss (j : ℕ) : ℝ := 2 * (x j + 0.82 * total j)

def radius (j : ℕ) : ℝ := 1.0125 + 0.00075 * (1/2)^j

def scale (j : ℕ) : ℝ := 37 * 1.415^j

theorem x_pos (j : ℕ) : 0 < x j := by
  match j with
  | 0 | 1 | 2 | 3 => norm_num [x]
  | j+4 => rw [x]; positivity

theorem x_limit : Tendsto x atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 4]
  simpa [x] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 0.000022

theorem total_succ (j : ℕ) : total (j+1) = total j + x j := sum_range_succ _ j

theorem total_nonneg (j : ℕ) : 0 ≤ total j :=
  sum_nonneg fun _ _ => (x_pos _).le

theorem tail_half (j : ℕ) : x (j+4+1) = x (j+4)/2 := by
  rw [show j+4+1 = j+1+4 by omega, x, x, pow_succ]
  ring

theorem tail_bound (j : ℕ) : total (j+4) + 2*x (j+4) < 0.46 := by
  induction j with
  | zero => norm_num [total, x, Finset.sum_range_succ]
  | succ j ih =>
    rw [show j+1+4 = j+4+1 by omega, total_succ, tail_half]
    linarith

theorem x_total (j : ℕ) : total j + x j < 0.46 := by
  match j with
  | 0 | 1 | 2 | 3 => norm_num [total, x, Finset.sum_range_succ]
  | j+4 => linarith [tail_bound j, x_pos (j+4)]

theorem factor_pos (j : ℕ) : 0 < factor j :=
  sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))

theorem factor_le (j : ℕ) : factor j ≤ 1 :=
  sub_le_self _ (by positivity)

theorem loss_pos (j : ℕ) : 0 < loss j := by
  unfold loss
  have := x_pos j
  have := total_nonneg j
  positivity

theorem safe (j : ℕ) : 0.08 < 1 - loss j * factor j := by
  have hu := mul_le_of_le_one_right (loss_pos j).le (factor_le j)
  have hl : loss j < 0.92 := by unfold loss; linarith [x_total j, total_nonneg j]
  linarith

theorem transition (j : ℕ) :
    0.868 * factor j * (x j)^2 ≤ (1 - loss j * factor j) * x (j+1) := by
  match j with
  | 0 | 1 | 2 | 3 => norm_num [loss, total, x, factor, Finset.sum_range_succ]
  | j+4 =>
    have hx : x (j+4) ≤ 0.000022 := by
      rw [x]
      exact mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))
    have hk := x_pos (j+4)
    have ht := mul_le_of_le_one_right hk.le (factor_le (j+4))
    rw [tail_half]
    have hu : 0.868 * factor (j+4) * x (j+4) ≤ (1 - loss (j+4)*factor (j+4)) / 2 := by
      linarith [safe (j+4)]
    nlinarith [mul_le_mul_of_nonneg_right hu hk.le]

theorem radius_gt (j : ℕ) : 1.0125 < radius j := by
  unfold radius
  exact lt_add_of_pos_right _ (by positivity)

theorem radius_one (j : ℕ) : 1 < radius j :=
  lt_trans (by norm_num) (radius_gt j)

theorem radius_pos (j : ℕ) : 0 ≤ radius j := by linarith [radius_one j]

theorem radius_anti : Antitone radius := by
  intro i j hij
  unfold radius
  gcongr 1.0125 + 0.00075 * ?_
  exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hij

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem scale_one (j : ℕ) : 1 ≤ scale j :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

theorem scale_succ (j : ℕ) : scale (j+1) = 1.415 * scale j := by
  rw [scale, scale, pow_succ]
  ring

end
end Theory.KitaevCut.Renewal.Newton
