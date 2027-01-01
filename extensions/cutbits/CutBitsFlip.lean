import CutBitsParity

/-!
# Permuting vector entries by a bit flip
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

def full (s n : ℕ) := broadcast s (2^n) (ones s)

theorem ones_lt (s : ℕ) : ones s < 2^s := by
  rw [ones_eq];exact Nat.sub_lt (by positivity) (by norm_num)

theorem full_lt (hs : 0 < s) (n : ℕ) : full s n < 2^(s*2^n) := by
  rw [full,broadcast_eq hs]
  exact pk_lt (fun _ _ => ones_lt _)

theorem dig_full (hs : 0 < s) (x : Cube n) :
    dig s (full s n) (index n x) = ones s := dig_rep hs (index_lt x) (ones_lt _)

theorem dig_right (s X i j : ℕ) :
    dig s (X >>> (s*j)) i = dig s X (i+j) := by
  rw [dig,dig,← Nat.shiftRight_add,Nat.mul_add,Nat.add_comm (s*j)]

theorem dig_left (s X i j : ℕ) :
    dig s (X <<< (s*j)) (i+j) = dig s X i := by
  rw [dig_eq,dig_eq,Nat.shiftLeft_eq,Nat.mul_add,Nat.add_comm (s*i),pow_add,
    ← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by positivity)]

def perm (s n j X : ℕ) : ℕ :=
  if j = n then X else
   (((X >>> (s*2^j)) &&& (full s n ^^^ mask s n j)) |||
    ((X <<< (s*2^j)) &&& mask s n j)) &&& full s n

theorem perm_lt (hs : 0 < s) (hx : X < 2^(s*2^n)) (j : ℕ) :
    perm s n j X < 2^(s*2^n) := by
  rw [perm]
  split
  · exact hx
  · exact lt_of_le_of_lt Nat.and_le_right (full_lt hs n)

theorem dig_perm (hs : 0 < s) (hj : j ≤ n) (x : Cube n) (X : ℕ) :
    dig s (perm s n j X) (index n x) = dig s X (index n (flip n j x)) := by
  rcases hj.eq_or_lt with rfl | hj
  · rw [perm,ite_eq_left rfl,flip_last]
  rw [perm,ite_eq_right hj.ne,dig_and,dig_full hs,dig_ones,dig_or,dig_and,dig_and,
    dig_xor,dig_full hs,dig_mask hs hj]
  cases hb : bit n j x with
  | false => simp [dig_ones,dig_right,flip_lower x hj hb]
  | true => simp [dig_ones,flip_upper x hj hb,dig_left]


end
end Theory.KitaevCut.CutBits
