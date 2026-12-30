import RenewalRadii

/-!
# Budgets for one Newton step

The scaled correction at step j is at most x j. The right inverse
at the lower radius has lost a fraction of its margin. The scalar
transition in RenewalMajorant covers this loss.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Newton
open Filter Topology
noncomputable section

variable {M B N R : ℝ}

theorem increment_le (hm : 1 ≤ M) (hb : 1 ≤ B) (j : ℕ) : increment M B j ≤ x j :=
  div_le_self (x_pos _).le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm hb) (scale_one _))

theorem remainder_le (hm : 1 ≤ M) (hb : 1 ≤ B) (j : ℕ) : remainder M B j ≤ x j := by
  have hm0 : 0 < M := by linarith
  have hb0 : 0 < B := by linarith
  have hs := scale_pos j
  have hu : x j < 1 := by linarith [x_total j, total_nonneg j]
  have hv : x j ≤ M := hu.le.trans hm
  have hi : 0 ≤ increment M B j := by unfold increment; have := x_pos j; positivity
  have he : 0.613*B*scale j*increment M B j = 0.613 * x j / M := by
    unfold increment
    field_simp
  rw [remainder, pow_two, ← mul_assoc, he]
  refine (mul_le_of_le_one_left hi ?_).trans (increment_le hm hb j)
  rw [div_le_iff₀ hm0]
  linarith [x_pos j]

theorem initial_step (hm : 0 < M) (hb : 0 < B) (h : M*N*B*37*R ≤ 0.31) :
    N*R ≤ increment M B 0 := by
  rw [increment, x, scale, pow_zero, mul_one, le_div_iff₀ (by positivity)]
  linarith

theorem safe_scaled (hm : 0 < M) (j : ℕ) : loss j / M * (M * factor j) < 1 := by
  rw [← mul_assoc, div_mul_cancel₀ _ hm.ne']
  linarith [safe j]

theorem budget (hm : 0 < M) (hb : 0 < B) (j : ℕ) :
    (M*factor j / (1 - loss j/M * (M*factor j))) * remainder M B j ≤
    increment M B (j+1) := by
  have hd : 0 < 1 - loss j * factor j := by linarith [safe j]
  have hs := scale_pos j
  have hp := factor_pos j
  have ht : 1.415 * 0.613 * factor j * (x j)^2 ≤ (1 - loss j * factor j) * x (j+1) :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (1.415:ℝ)*0.613 ≤ 0.868) hp.le)
      (sq_nonneg _)) (transition j)
  rw [← mul_assoc (loss j/M), div_mul_cancel₀ _ hm.ne']
  unfold remainder increment
  rw [scale_succ]
  field_simp
  rw [div_le_iff₀ (by linarith : 0 < 1 - factor j * loss j)]
  linarith

theorem remainder_limit (hm : 1 ≤ M) (hb : 1 ≤ B) :
    Tendsto (remainder M B) atTop (𝓝 0) := by
  have hb0 : 0 < B := by linarith
  refine squeeze_zero (fun j => ?_) (remainder_le hm hb) x_limit
  unfold remainder
  have := scale_pos j
  positivity

end
end Theory.KitaevCut.Renewal.Newton
