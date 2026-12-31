import GrowthVariance

/-!
# A large increase in normalized counts persists at the following indices
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Growth
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Probe Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

def loss (k j : ℕ) : ℝ := (k:ℝ)*j/((k:ℝ)-j+1)

def excess (n k j : ℕ) : ℝ := (1+(k:ℝ)/((k:ℝ)-j+1))*mean n k j - loss k j

theorem excess_step (n : ℕ) (hj : j < k) :
    ((j:ℝ) + 1 - excess n k (j+1)) * paths n k (j+1) =
      (2*(k:ℝ)-j) * paths n k j := by
  have hd : 0 < (k:ℝ)-j := sub_pos.mpr (by exact_mod_cast hj)
  rw [excess,loss,Nat.cast_add,Nat.cast_one,show (k:ℝ)-(j+1)+1=(k:ℝ)-j by ring]
  field_simp
  linear_combination (2*(k:ℝ)-j) * mean_step n hj

theorem diff_loss (h : i ≤ j) (hj : 4*j ≤ k) :
    loss k j - loss k i ≤ 2*((j:ℝ)-i) := by
  have h1 : (i:ℝ) ≤ j := by exact_mod_cast h
  have h2 : 4*(j:ℝ) ≤ k := by exact_mod_cast hj
  have hp : 0 < (k:ℝ)-j+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hq : 0 < (k:ℝ)-i+1 := by linarith
  have hb : (k:ℝ)*(k+1) ≤ 2*((k:ℝ)-j+1)*((k:ℝ)-i+1) := by
    have ht := mul_self_le_mul_self (by positivity : 0 ≤ 3*((k:ℝ)+1)/4)
      (show 3*((k:ℝ)+1)/4 ≤ (k:ℝ)-j+1 by linarith)
    nlinarith only [ht,sq_nonneg ((k:ℝ)+1),mul_le_mul_of_nonneg_left
      (show (k:ℝ)-j+1 ≤ (k:ℝ)-i+1 by linarith) hp.le,Nat.cast_nonneg (α := ℝ) k]
  unfold loss
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h1)]

theorem persists (n : ℕ) (h : i ≤ j) (hj : 4*j ≤ k) :
    excess n k i ≤ excess n k j + 2*((j:ℝ)-i) := by
  have h1 : (i:ℝ) ≤ j := by exact_mod_cast h
  have h2 : (j:ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
  have hd : 0 < (k:ℝ)-j+1 := by linarith
  have he : 0 < (k:ℝ)-i+1 := by linarith
  have ht := one_div_le_one_div_of_le hd
    (show (k:ℝ)-j+1 ≤ k-i+1 by linarith)
  have ha : 1+(k:ℝ)/((k:ℝ)-i+1) ≤ 1+k/((k:ℝ)-j+1) := by
    simpa only [mul_one_div] using add_le_add_right
      (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)) 1
  unfold excess
  linarith only [diff_loss h hj, mul_le_mul ha (mean_mono n h (by omega : j ≤ k))
    (mean_nonneg n k i) (by positivity)]

end
end Theory.KitaevPauli.Ring.Growth
