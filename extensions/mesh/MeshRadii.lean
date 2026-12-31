import MeshFail

/-!
# Uniform comparisons in a closed cell
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe.Mesh
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter KitaevBlock.Tilt
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

theorem local_ratio (hb : β ∈ Icc (11/24:ℝ) (1/2)) (hn : Near n α β)
    (hN : 144 ≤ n+3) : 43/44*β ≤ α ∧ α ≤ 45/44*β := by
  have h1 : (12:ℝ) ≤ Real.sqrt ((n+3:ℕ):ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hN)
  have h2 := (mul_le_mul_of_nonneg_left h1 (abs_nonneg (α-β))).trans hn
  have h3 : |α-β| ≤ 1/96 := by linarith only [h2]
  constructor <;> linarith only [(abs_le.mp h3).1,(abs_le.mp h3).2,hb.1]

theorem fail_root (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hf : ¬ Test n α) :
    6/5 < Real.sqrt (2 * densityE α) * Real.sqrt ((n+3:ℕ):ℝ) := by
  rw [← Real.sqrt_mul' _ (by positivity)]
  apply Real.lt_sqrt_of_sq_lt
  linarith only [fail_density ha hf]

theorem pass_root (ha : α ∈ Icc (11/24:ℝ) (1/2)) (ht : Test n α) :
    Real.sqrt (2 * densityE α) * Real.sqrt ((n+3:ℕ):ℝ) < 5 := by
  rw [← Real.sqrt_mul' _ (by positivity),Real.sqrt_lt' (by norm_num : (0:ℝ) < 5)]
  linarith only [pass_density ha ht]

theorem fail_near (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hb : β ∈ Icc (11/24:ℝ) (1/2))
    (hf : ¬ Test n β) (hn : Near n α β) :
    9/10 < Real.sqrt (2 * densityE α) * Real.sqrt ((n+3:ℕ):ℝ) := by
  have h1 := (local_ratio hb hn (by have := failure_size hb hf; omega)).1
  have h2 := mul_lt_mul_of_pos_left (fail_root hb hf) (show 0 < α by linarith [ha.1])
  have hv := (abs_le.mp (density_sqrt_compare (window_mem ha) (window_mem hb))).1
  rw [abs_sub_comm β α] at hv
  have h3 := mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg ((n+3:ℕ):ℝ))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ β by linarith [hb.1])
  unfold Near at hn
  linarith only [h1,h2,h3,hn,hb.1]

theorem pass_near (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hb : β ∈ Icc (11/24:ℝ) (1/2))
    (ht : Test n β) (hn : Near n α β) :
    Real.sqrt (2 * densityE α) * Real.sqrt ((n+3:ℕ):ℝ) < 27/5 := by
  rcases le_or_gt 144 (n+3) with h|h
  · have h1 := (local_ratio hb hn h).2
    have h2 := mul_lt_mul_of_pos_left (pass_root hb ht) (show 0 < α by linarith [ha.1])
    have hv := (abs_le.mp (density_sqrt_compare (window_mem ha) (window_mem hb))).2
    rw [abs_sub_comm β α] at hv
    have h3 := mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg ((n+3:ℕ):ℝ))
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ β by linarith [hb.1])
    unfold Near at hn
    linarith only [h1,h2,h3,hn,hb.1]
  · have h1 : Real.sqrt ((n+3:ℕ):ℝ) ≤ 12 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by norm_num,by norm_num; exact_mod_cast h.le⟩
    have h2 : Real.sqrt (2*densityE α) ≤ 1-2*α := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith [ha.2],by linarith only [density_upper (window_mem ha)]⟩
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (2*densityE α))
    linarith only [h3,h2,ha.1]

end
end Theory.KitaevPauli.Ring.Probe.Mesh
