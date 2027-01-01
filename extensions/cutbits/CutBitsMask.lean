import CutBitsIndex

/-!
# Selecting all slots with a given bit set
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

def ones (s : ℕ) := (1 <<< s) - 1
theorem ones_eq (s : ℕ) : ones s = 2^s-1 := by rw [ones,Nat.shiftLeft_eq,one_mul]

theorem dig_low (s X i : ℕ) : dig s X (2*i) = dig (2*s) X i % 2^s := by
  rw [dig_eq,dig_eq,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : s ≤ 2*s)),
    show s*(2*i) = 2*s*i by ring]

theorem dig_high (s X i : ℕ) : dig s X (2*i+1) = dig (2*s) X i / 2^s := by
  rw [dig_eq,dig_eq,show s * (2*i+1) = (2*s)*i + s by ring,pow_add,← Nat.div_div_eq_div_mul,
    show (2:ℕ)^(2*s) = 2^s*2^s by rw [two_mul,pow_add],Nat.mod_mul_right_div_self]

theorem dig_bound (s X i : ℕ) : dig s X i < 2^s := by
  rw [dig_eq]; exact Nat.mod_lt _ (by positivity)

theorem dig_rep (hs : 0 < s) (hi : i < m) (hx : X < 2^s) :
    dig s (broadcast s m X) i = X := by
  rw [broadcast_eq hs]
  exact dig_pk (f := fun _ => X) (fun _ _ => hx) hi

noncomputable def mask : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 0
  | s, n+1, 0 => (ones (2*s*2^n) / ones (2*s)) * (ones s <<< s)
  | s, n+1, j+1 => mask (2*s) n j

theorem two_ones (s : ℕ) : ones (2*s) = ones s + 2^s * ones s := by
  rw [ones_eq,ones_eq,two_mul,pow_add]
  have h : 1 ≤ (2:ℕ)^s := Nat.pow_pos (by decide)
  have e := Nat.mul_sub (2^s) (2^s) 1
  rw [mul_one] at e
  have le := Nat.mul_le_mul_left (2^s) h
  rw [mul_one] at le
  omega

theorem lo_ones (s : ℕ) : ones (2*s) % 2^s = ones s := by
  rw [two_ones,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  rw [ones_eq];exact Nat.sub_lt (by positivity) (by norm_num)

theorem hi_ones (s : ℕ) : ones (2*s) / 2^s = ones s := by
  rw [two_ones,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt,zero_add]
  rw [ones_eq];exact Nat.sub_lt (by positivity) (by norm_num)

theorem dig_first (hs : 0 < s) (x : Cube n) :
    dig (2*s) (mask s (n+1) 0) (index n x) = ones s * 2^s := by
  rw [mask,show (ones (2*s*2^n) / ones (2*s)) * (ones s <<< s) =
    broadcast (2*s) (2^n) (ones s <<< s) by rw [broadcast, ones_eq (2*s)];rfl,
    Nat.shiftLeft_eq]
  apply dig_rep (by positivity) (index_lt x)
  rw [ones_eq,two_mul,pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by norm_num)) (by positivity)

theorem dig_mask (hs : 0 < s) (hj : j < n) (x : Cube n) :
    dig s (mask s n j) (index n x) = if bit n j x then ones s else 0 := by
  induction n generalizing s j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      cases x with
      | inl x =>
        rw [ixL,dig_low,dig_first hs,Nat.mul_mod_left]
        rfl
      | inr x =>
        rw [ixR,dig_high,dig_first hs,Nat.mul_div_cancel _ (by positivity)]
        rfl
    | succ j =>
      have h := ih (s := 2*s) (by positivity) (Nat.lt_of_succ_lt_succ hj)
      cases x with
      | inl x =>
        change _ = if bit n j x then ones s else 0
        rw [ixL,dig_low,mask,h]
        cases bit n j x <;> simp [lo_ones]
      | inr x =>
        change _ = if bit n j x then ones s else 0
        rw [ixR,dig_high,mask,h]
        cases bit n j x <;> simp [hi_ones]

end
end Theory.KitaevCut.CutBits
