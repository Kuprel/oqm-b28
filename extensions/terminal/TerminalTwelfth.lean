import TerminalEstimate

/-!
# All comparisons in the last twelfth of each row
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Terminal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

/-- A strict bound for the ratio of counts per choice of marked positions. -/
theorem thirteen (n : ℕ) (hj : j < k) :
    (j+1)*count n k (j+1) < 13*(k-j)*count n k j := by
  have hp : 0 < Real.log (6/5) := Real.log_pos (by norm_num)
  have h := compare (by positivity) values.1 (by norm_num) (by norm_num) values.2 n hj
  have hd : (0:ℝ) < 2*Real.log (6/5) := by positivity
  have q : ((j+1:ℕ):ℝ)*count n k (j+1) < 13*((k:ℝ)-j)*count n k j := by
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [h]
  rw [← Nat.cast_sub hj.le] at q
  exact_mod_cast q

theorem last_twelfth (n : ℕ) (hj : j < k) (hi : 11*k ≤ 12*j) :
    (j+1)*count n k (j+1) < (2*k-j)*count n k j :=
  (thirteen n hj).trans_le (Nat.mul_le_mul_right (count n k j) (by omega))

theorem increase_location (n : ℕ) (hj : j < k)
    (hi : (2*k-j)*count n k j ≤ (j+1)*count n k (j+1)) :
    12*j < 11*k :=
  lt_of_not_ge fun h => (last_twelfth n hj h).not_ge hi

end
end Theory.KitaevPauli.Ring.Terminal
