import MeshRadii

/-!
# Positive lower and upper bounds on whole grid cells
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe.Mesh
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter KitaevBlock.Tilt
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

theorem fail_cell (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hm : 0 < m) (hj : j ≤ m)
    (hf : ¬ PassAt m j) (hn : Near (sizeIndex m) α (sample m j)) :
    3/20 < (m:ℝ)*Real.sqrt (2*densityE α) := by
  have h := fail_near ha (sample_mem hm hj) (mt (passAt_iff hm hj).mpr hf) hn
  rw [root_size hm] at h
  linarith only [h]

theorem pass_cell (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hm : 0 < m) (hj : j ≤ m)
    (ht : PassAt m j) (hn : Near (sizeIndex m) α (sample m j)) :
    (m:ℝ)*Real.sqrt (2*densityE α) < 9/10 := by
  have h := pass_near ha (sample_mem hm hj) ((passAt_iff hm hj).mp ht) hn
  rw [root_size hm] at h
  linarith only [h]

theorem row_square (ha : α ∈ Icc (11/24:ℝ) (1/2)) (m : ℕ) :
    ((m:ℝ)*Real.sqrt (2*densityE α))^2 = 2*(m:ℝ)^2*densityE α := by
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (density_nonneg (window_mem ha)))]
  ring

theorem fail_row (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hm : 0 < m) (hf : ¬ PassNear m α) :
    9 < 800*(m:ℝ)^2*densityE α := by
  have h := fail_cell ha hm (closest_le ha.1 m) hf (about ha.2 hm)
  have hs := pow_lt_pow_left₀ h (by norm_num) (by decide : 2 ≠ (0:ℕ))
  rw [row_square ha] at hs
  linarith only [hs]

theorem pass_row (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hm : 0 < m) (ht : PassNear m α) :
    200*(m:ℝ)^2*densityE α < 81 := by
  have h := pass_cell ha hm (closest_le ha.1 m) ht (about ha.2 hm)
  have hs := pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ (0:ℕ))
  rw [row_square ha] at hs
  linarith only [hs]

end
end Theory.KitaevPauli.Ring.Probe.Mesh
