import MeshCover

/-!
# A finite upper bound on the height of any return to positive density
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe.Mesh
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter KitaevBlock.Tilt
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

theorem mark_root (hm : 0 < m) (hj : j ∈ good m) :
    (m:ℝ)*Real.sqrt (2*densityE (sample m j)) < 5/6 := by
  obtain ⟨h1,h2⟩ := in_good.mp hj
  have h := pass_root (sample_mem hm h1) ((passAt_iff hm h1).mp h2)
  rw [root_size hm] at h
  linarith only [h]

theorem return_root (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hm : 0 < m)
    (ht : closest m α ≤ extent m) :
    22*(m:ℝ)*Real.sqrt (2*densityE α) < (missing m:ℝ)+21 := by
  obtain ⟨j,hj,h1⟩ := nearby_sample hm ha.2 ht
  have hb := sample_mem hm (in_good.mp hj).1
  have h2 := mul_lt_mul_of_pos_left (mark_root hm hj) (show 0 < α by linarith [ha.1])
  have hv := (abs_le.mp (density_sqrt_compare (window_mem ha) (window_mem hb))).2
  rw [abs_sub_comm (sample m j) α] at hv
  have h3 := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 48*(m:ℝ))
  have h4 := mul_le_mul_of_nonneg_right hb.1
    (show 0 ≤ (m:ℝ)*Real.sqrt (2*densityE α) by positivity)
  linarith only [h1,h2,h3,h4,ha.2]

theorem return_bound (hp : FirstZero p) (hl : 11/24 ≤ p) (hm : 0 < m)
    (ha : α ∈ Icc p (1/2:ℝ)) :
    968*(m:ℝ)^2*densityE α < ((missing m:ℝ)+21)^2 := by
  have hw : α ∈ Icc (11/24:ℝ) (1/2) := ⟨hl.trans ha.1,ha.2⟩
  have h := return_root hw hm (closest_before hp hl hm ha.1)
  rw [mul_assoc] at h
  have hs := pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ (0:ℕ))
  rw [mul_pow,row_square hw] at hs
  linarith only [hs]

theorem omissions_forced (hp : FirstZero p) (hl : 11/24 ≤ p) (hm : 0 < m)
    (ha : α ∈ Icc p (1/2:ℝ)) (he : 0 < densityE α) :
    22*Real.sqrt (2*densityE α) - 21/(m:ℝ) < (missing m:ℝ)/(m:ℝ) ∧
      0 < Real.sqrt (2*densityE α) := by
  have h := return_root ⟨hl.trans ha.1,ha.2⟩ hm (closest_before hp hl hm ha.1)
  refine ⟨?_,by positivity⟩
  rw [sub_lt_iff_lt_add,← add_div,lt_div_iff₀ (by positivity)]
  linarith only [h]

end
end Theory.KitaevPauli.Ring.Probe.Mesh
