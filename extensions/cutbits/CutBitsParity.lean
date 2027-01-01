import CutBitsMask

/-!
# Computing signs of prefix parities in parallel
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

theorem dig_xor (s X Y i : ℕ) : dig s (X ^^^ Y) i = dig s X i ^^^ dig s Y i := by
  rw [dig_eq,dig_eq,dig_eq,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem dig_or (s X Y i : ℕ) : dig s (X ||| Y) i = dig s X i ||| dig s Y i := by
  rw [dig_eq,dig_eq,dig_eq,Nat.or_div_two_pow,Nat.or_mod_two_pow]

theorem dig_ones (s X i : ℕ) : dig s X i &&& ones s = dig s X i := by
  rw [ones_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (dig_bound _ _ _)]

noncomputable def par (n : ℕ) : ℕ → Cube n → Bool
  | 0, _ => false
  | j+1, x => par n j x ^^ bit n j x

def sign (n j : ℕ) (x : Cube n) : ℤ := if par n j x then -1 else 1

theorem parL (x : Cube n) (j : ℕ) : par (n+1) (j+1) (Sum.inl x) = par n j x := by
  induction j with
  | zero => rfl
  | succ j ih => erw [par,ih];rfl

theorem parR (x : Cube n) (j : ℕ) : par (n+1) (j+1) (Sum.inr x) = !par n j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    erw [par,ih,par]
    change (!par n j x ^^ bit n j x) = !(par n j x ^^ bit n j x)
    cases par n j x <;> cases bit n j x <;> rfl

theorem signL (x : Cube n) (j : ℕ) : sign (n+1) (j+1) (Sum.inl x) = sign n j x := by
  erw [sign,parL,sign]

theorem signR (x : Cube n) (j : ℕ) : sign (n+1) (j+1) (Sum.inr x) = -sign n j x := by
  erw [sign,parR,sign]; cases par n j x <;> simp

noncomputable def odd (s n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => odd s n j ^^^ mask s n j

theorem dig_odd (hs : 0 < s) (hj : j ≤ n) (x : Cube n) :
    dig s (odd s n j) (index n x) = if par n j x then ones s else 0 := by
  induction j with
  | zero => simp [odd,dig_eq,par]
  | succ j ih =>
    rw [odd,dig_xor,ih (by omega),dig_mask hs hj,par]
    cases par n j x <;> cases bit n j x <;> simp


end
end Theory.KitaevCut.CutBits
