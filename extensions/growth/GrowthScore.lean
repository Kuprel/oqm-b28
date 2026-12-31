import GrowthPersist

/-!
# Comparing consecutive counts after normalization by the binomial coefficients
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Growth
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Probe Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

def level (n k j : ℕ) : ℝ :=
  paths n k j / (((n+3:ℕ):ℝ)^k * ((2*k).choose j:ℝ))

def height (n k j : ℕ) : ℝ := log (level n k j)

theorem level_pos (n : ℕ) (hj : j ≤ k) : 0 < level n k j :=
  div_pos (paths_pos n hj) (mul_pos (by positivity)
    (by exact_mod_cast Nat.choose_pos (show j ≤ 2*k by omega)))

theorem tilt_step (n : ℕ) (hj : j < k) :
    (j+1-excess n k (j+1)) * level n k (j+1) =
      ((j:ℝ)+1) * level n k j := by
  have h1 : 0 < ((2*k).choose (j+1):ℝ) :=
    by exact_mod_cast Nat.choose_pos (show j+1 ≤ 2*k by omega)
  have h2 : 0 < ((2*k).choose j:ℝ) :=
    by exact_mod_cast Nat.choose_pos (show j ≤ 2*k by omega)
  have hb : ((2*k).choose (j+1):ℝ) * ((j:ℝ)+1) =
      ((2*k).choose j:ℝ)*(2*(k:ℝ)-j) := by
    have h := congrArg (fun u : ℕ => (u:ℝ)) (Nat.choose_succ_right_eq (2*k) j)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : j ≤ 2*k)] at h
    push_cast at h
    exact h
  rw [level,level,← mul_div_assoc,← mul_div_assoc,excess_step n hj]
  field_simp
  linear_combination -paths n k j * hb

theorem height_lower (n : ℕ) (hj : j < k) :
    excess n k (j+1) ≤ ((j:ℝ)+1)*(height n k (j+1) - height n k j) := by
  have hp := level_pos n hj.le
  have hq := level_pos n hj
  have hu := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at hu
  have hz : ((j:ℝ)+1) * (level n k j / level n k (j+1)) = j+1-excess n k (j+1) := by
    rw [← mul_div_assoc,div_eq_iff hq.ne',tilt_step n hj]
  unfold height
  linarith only [hz,mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ j+1)]

theorem height_upper (n : ℕ) (hj : j < k) (he : 0 ≤ ε) (hl : ε ≤ 1/2)
    (hs : excess n k (j+1) ≤ ε*(j+1)) :
    height n k (j+1) - height n k j ≤ 2*ε := by
  have hp := level_pos n hj.le
  have hq := level_pos n hj
  have hu := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hu
  refine hu.trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  have hh : (1-ε)*level n k (j+1) ≤ level n k j := by
    apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)+1 by positivity)
    rw [← tilt_step n hj,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hq.le
    linarith
  have hb : 1 ≤ (2*ε+1)*(1-ε) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*ε+1),
    mul_le_mul_of_nonneg_right hb hq.le]

end
end Theory.KitaevPauli.Ring.Growth
