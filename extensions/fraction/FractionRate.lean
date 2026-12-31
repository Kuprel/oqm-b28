import FractionQuadratic

/-!
# Lower bounds on every one-step gain
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Fraction
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Terminal
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem row_sum (hs : 0 ≤ s) (n : ℕ) (w : Config n) :
    baseRate s n ≤ (kernel s n *ᵥ (fun _ => 1)) w := by
  have he : baseRate s n = ∑ _ : Fin (n+3), (1+s) := by simp [baseRate,mul_add]
  rw [kernel_row,he]
  apply Finset.sum_le_sum
  intro i _
  unfold idle jump
  split <;> linarith

theorem more_paths (hs : 0 ≤ s) (n k : ℕ) :
    baseRate s n * paths s n k ≤ paths s n (k+1) := by
  have he : paths s n (k+1) =
      ∑ w, ∑ v, (kernel s n^k) w v * (kernel s n *ᵥ (fun _ => 1)) v := by
    unfold paths total
    rw [pow_succ]
    apply Finset.sum_congr rfl
    intro w _
    simp only [Matrix.mul_apply,mulVec,dotProduct,mul_one,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he,paths,total,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (row_sum hs n v) (entries_pow (kernel_nonneg hs n) k w v)

theorem gain_raw (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    gain α n k = paths (parameter α) n (k+1) /
      (paths (parameter α) n k * factor (parameter α) n) := by
  have hf := factor_pos (parameter_pos ha).le n
  have hp := paths_pos (parameter_pos ha).le n k
  rw [gain,mass,mass,pow_succ]
  field_simp

def floorRatio (α : ℝ) (n : ℕ) := floorRate (parameter α) n / factor (parameter α) n

theorem floor_pos (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : 0 < floorRatio α n := by
  apply div_pos _ (factor_pos (parameter_pos ha).le n)
  have h := parameter_pos ha
  unfold floorRate baseRate
  positivity

theorem floor_gain (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    7*floorRatio α n ≤ 5*gain α n k := by
  have hf := factor_pos (parameter_pos ha).le n
  have hp := paths_pos (parameter_pos ha).le n k
  rw [floorRatio,floorRate,gain_raw ha,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ hf (mul_pos hp hf)]
  linarith only [mul_le_mul_of_nonneg_right (more_paths (parameter_pos ha).le n k) hf.le]

theorem floor_root (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    7*floorRatio α n ≤ 5*root α n :=
  (floor_gain ha n (2*0)).trans (mul_le_mul_of_nonneg_left (gain_upper ha n 0) (by norm_num))

end
end Theory.KitaevPauli.Ring.Fraction
