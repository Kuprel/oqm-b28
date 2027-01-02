import QuadraticCountsCompare

/-! Divide by the full product of the two binomial rows. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.QuadraticCounts
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open TiltedReturns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

def ratio (n k i j : ℕ) : ℝ := (entry n k i j:ℝ) / bin2 n k i j
def shortfall (n k i j : ℕ) := (k:ℝ)^2*(1-ratio n k i j)

theorem twin_pos (hi : i ≤ k) (hj : j ≤ k) : 0 < twin k i j :=
  mul_pos (by exact_mod_cast Nat.choose_pos hi) (by exact_mod_cast Nat.choose_pos hj)

theorem binomial (n k i j : ℕ) : (bin2 n k i j:ℝ) = volume n k*twin k i j := by
  rw [bin2,twin,volume]
  push_cast
  ring

theorem twin_shift (hk : 0 < k) (i j : ℕ) :
    (k:ℝ)^2*twin (k-1) i j = ((i+1:ℕ):ℝ)*(j+1:ℕ)*twin k (i+1) (j+1) := by
  cases k with
  | zero => omega
  | succ k =>
    have hm : (k+1)^2*(k.choose i*k.choose j) =
        (i+1)*(j+1)*((k+1).choose (i+1)*(k+1).choose (j+1)) := by
      calc
        _ = ((k+1)*k.choose i)*((k+1)*k.choose j) := by ring
        _ = _ := by rw [Nat.add_one_mul_choose_eq,Nat.add_one_mul_choose_eq k j];ring
    rw [Nat.add_sub_cancel,twin,twin]
    exact_mod_cast hm

theorem identity (n : ℕ) (hi : i < k) (hj : j < k) :
    shortfall n k (i+1) (j+1)*twin (k-1) i j =
      ((i+1:ℕ):ℝ)*(j+1:ℕ)*loss n k i j := by
  have h0 := volume_pos n k
  have h1 := twin_pos (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt hj)
  have h2 := congrArg (fun z : ℕ => (z:ℝ)) (missing_entry n k i j)
  rw [binomial,Nat.cast_add] at h2
  rw [shortfall,ratio,binomial,loss]
  have he : 1 - (entry n k (i+1) (j+1):ℝ)/(volume n k*twin k (i+1) (j+1)) =
      (cell (lossPoly n k) i j:ℝ)/(volume n k*twin k (i+1) (j+1)) := by
    rw [sub_eq_iff_eq_add,← add_div,eq_div_iff (by positivity)]
    linarith only [h2]
  rw [he,mul_right_comm,twin_shift (show 0 < k by omega)]
  field_simp

theorem zero_left (n : ℕ) (hj : j ≤ k) : shortfall n k 0 j = 0 := by
  have h : 0 < (bin2 n k 0 j:ℝ) := by rw [binomial];exact mul_pos (volume_pos _ _) (twin_pos (by omega) hj)
  rw [shortfall,ratio,first_row,div_self h.ne',sub_self,mul_zero]

theorem zero_right (n : ℕ) (hi : i ≤ k) : shortfall n k i 0 = 0 := by
  have h : 0 < (bin2 n k i 0:ℝ) := by rw [binomial];exact mul_pos (volume_pos _ _) (twin_pos hi (by omega))
  rw [shortfall,ratio,first_column,div_self h.ne',sub_self,mul_zero]

end
end Theory.KitaevPauli.Ring.QuadraticCounts
