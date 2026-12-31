import ProbeGrid

/-!
# Rounding the coupling to the nearest sample
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

def closest (m : ℕ) (α : ℝ) := ⌊24*(m:ℝ)*(1/2-α)+1/2⌋₊

theorem closest_le (ha : (11/24:ℝ) ≤ α) (m : ℕ) : closest m α ≤ m := by
  apply Nat.le_of_lt_succ
  rw [closest,Nat.floor_lt' (Nat.succ_ne_zero m),Nat.cast_succ]
  have h := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) m)
  linarith only [h]

theorem closest_anti (m : ℕ) : Antitone (closest m) := by
  intro α β h
  exact Nat.floor_mono (add_le_add_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h (1/2)) (by positivity : (0:ℝ) ≤ 24*m)) _)

theorem about (ha : α ≤ 1/2) (hm : 0 < m) :
    Near (sizeIndex m) α (sample m (closest m α)) := by
  have h0 : 0 ≤ 24*(m:ℝ)*(1/2-α)+1/2 :=
    add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ha)) (by norm_num)
  have h1 : (closest m α:ℝ) ≤ 24*(m:ℝ)*(1/2-α)+1/2 := Nat.floor_le h0
  have h2 : 24*(m:ℝ)*(1/2-α)+1/2 < (closest m α:ℝ)+1 := Nat.lt_floor_add_one _
  have h3 : (α-sample m (closest m α)) * (6*m) =
      (closest m α:ℝ)/4 - 6*m*(1/2-α) := by
    rw [sample]
    field_simp
    ring
  rw [Near,root_size hm,← abs_of_pos (show (0:ℝ)<6*m by positivity),← abs_mul,h3,abs_le]
  constructor <;> linarith only [h1,h2]

theorem closest_at_sample (hm : 0 < m) (j : ℕ) : closest m (sample m j) = j := by
  have h : 24*(m:ℝ)*(1/2-sample m j)+1/2 = (j:ℝ)+1/2 := by
    rw [sample,sub_sub_cancel,mul_div_cancel₀ _ (by positivity)]
  rw [closest,h]
  exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith,by linarith⟩

theorem closest_near (ha : α ≤ 1/2) (hm : 0 < m) :
    |α-sample m (closest m α)| ≤ 1/(48*m) := by
  have h := about ha hm
  rw [Near,root_size hm] at h
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 48*m)]
  linarith only [h]

end
end Theory.KitaevPauli.Ring.Probe
