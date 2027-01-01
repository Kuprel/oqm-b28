import LaneCheck

/-!
# Bit masks for swapping the row and column addresses of a packed matrix
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def stripes (w : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (2^w-1) (fun k r => r ||| (r <<< (2^k * (w+w))))

theorem stripes_bit {w j : ℕ} (hj : j < w+w) (k t : ℕ) :
    (stripes w k).testBit (t*(w+w) + j) = decide (t < 2^k ∧ j < w) := by
  have h (r s : ℕ) (hrs : r < s) : r*(w+w) + j < s*(w+w) := by
    have h' := Nat.mul_le_mul_right (w+w) hrs
    rw [Nat.succ_mul] at h'
    omega
  induction k generalizing t with
  | zero =>
    change (2^w-1:ℕ).testBit _ = _
    rw [Nat.testBit_two_pow_sub_one,pow_zero]
    by_cases ht : t < 1
    · have : t = 0 := by omega
      simp [this]
    · have h' := Nat.mul_le_mul_right (w+w) (le_of_not_gt ht)
      rw [one_mul] at h'
      simp [ht,show ¬t*(w+w)+j < w by omega]
  | succ k ih =>
    change (stripes w k ||| (stripes w k <<< (2^k * (w+w)))).testBit _ = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih t, pow_succ]
    by_cases ht : t < 2^k
    · simp [ht, not_le.mpr (h _ _ ht), show t < 2^k*2 by omega]
    · have hu : 2^k ≤ t := le_of_not_gt ht
      have he := Nat.mul_le_mul_right (w+w) hu
      have hd : t*(w+w)+j - 2^k*(w+w) = (t-2^k)*(w+w)+j := by rw [Nat.sub_mul]; omega
      rw [hd, ih]
      simp [ht,show t*(w+w)+j ≥ 2^k*(w+w) by omega,show t-2^k < 2^k ↔ t < 2^k*2 by omega]

def interleave (w k x y : ℕ) :=
  (x &&& stripes w k) ||| ((y &&& stripes w k) <<< w)

theorem interleave_left (w k x y : ℕ) {t j : ℕ} (ht : t < 2^k) (hj : j < w) :
    (interleave w k x y).testBit (t*(w+w)+j) = x.testBit (t*(w+w)+j) := by
  rw [interleave,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_and,
    stripes_bit (by omega : j < w+w)]
  cases t with
  | zero => simp [hj,not_le.mpr hj]
  | succ t =>
    have hd : (t+1)*(w+w)+j-w = t*(w+w)+(w+j) := by rw [Nat.succ_mul]; omega
    rw [hd,stripes_bit (by omega : w+j < w+w)]
    simp [ht,hj]

theorem interleave_right (w k x y : ℕ) {t j : ℕ} (ht : t < 2^k) (hj : j < w) :
    (interleave w k x y).testBit (t*(w+w)+(w+j)) = y.testBit (t*(w+w)+j) := by
  have hd : t*(w+w)+(w+j)-w = t*(w+w)+j := by omega
  rw [interleave,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_and,
    stripes_bit (by omega : w+j < w+w),hd,stripes_bit (by omega : j < w+w)]
  simp [ht,hj,show t*(w+w)+(w+j) ≥ w by omega]

end
end Theory.KitaevCut.Lane
