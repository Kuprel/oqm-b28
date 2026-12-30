import RenewalFitted

/-!
# A Newton majorant when the two inverse bounds are close

Each step consumes two thirds of the available excess radius. Use a
constant inverse bound after the initial solve. The required radius
factor falls from 37 to 32. The first correction is allowed size 1/4
in these new units.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Newton.Thirds
open Filter Topology Finset
noncomputable section

def x : ℕ → ℝ
  | 0 => 0.25
  | 1 => 0.133
  | 2 => 0.063
  | 3 => 0.021
  | 4 => 0.0026
  | n+5 => 0.00005 * (1/2)^n

def total (j : ℕ) : ℝ := ∑ i ∈ range j, x i

def loss (j : ℕ) : ℝ := 2 * (x j + 0.867 * total j)

def radius (j : ℕ) : ℝ := 1.0125 + 0.00075 * (1/3)^j

def scale (j : ℕ) : ℝ := 32 * 1.733^j

theorem x_pos (j : ℕ) : 0 < x j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 => norm_num [x]
  | j+5 => rw [x]; positivity

theorem x_limit : Tendsto x atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 5]
  simpa [x] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 0.00005

theorem total_succ (j : ℕ) : total (j+1) = total j + x j := sum_range_succ _ j

theorem total_nonneg (j : ℕ) : 0 ≤ total j :=
  sum_nonneg fun _ _ => (x_pos _).le

theorem tail_half (j : ℕ) : x (j+5+1) = x (j+5)/2 := by
  rw [show j+5+1 = j+1+5 by omega, x, x, pow_succ]
  ring

theorem tail_bound (j : ℕ) : total (j+5) + 2*x (j+5) < 0.47 := by
  induction j with
  | zero => norm_num [total, x, Finset.sum_range_succ]
  | succ j ih =>
    rw [show j+1+5 = j+5+1 by omega, total_succ, tail_half]
    linarith

theorem x_total (j : ℕ) : total j + x j < 0.47 := by
  match j with
  | 0 | 1 | 2 | 3 | 4 => norm_num [total, x, Finset.sum_range_succ]
  | j+5 => linarith [tail_bound j, x_pos (j+5)]

theorem loss_pos (j : ℕ) : 0 < loss j := by
  unfold loss
  have := x_pos j
  have := total_nonneg j
  positivity

theorem safe (j : ℕ) : 0.06 < 1 - loss j := by
  have hl : loss j < 0.94 := by unfold loss; linarith [x_total j, total_nonneg j]
  linarith

theorem transition (j : ℕ) :
    1.063 * (x j)^2 ≤ (1 - loss j) * x (j+1) := by
  match j with
  | 0 | 1 | 2 | 3 | 4 => norm_num [loss, total, x, Finset.sum_range_succ]
  | j+5 =>
    have hx : x (j+5) ≤ 0.00005 := by
      rw [x]
      exact mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))
    have hk := x_pos (j+5)
    rw [tail_half]
    have hu : 1.063 * x (j+5) ≤ (1 - loss (j+5)) / 2 := by
      linarith [safe (j+5)]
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
  exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) hij

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem scale_one (j : ℕ) : 1 ≤ scale j :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

theorem scale_succ (j : ℕ) : scale (j+1) = 1.733 * scale j := by
  rw [scale, scale, pow_succ]
  ring

end
end Theory.KitaevCut.Renewal.Newton.Thirds
