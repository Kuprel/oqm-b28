import CutTestLoad

/-!
# Constructing bit masks with shifts and additions
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

noncomputable def copies (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let r := copies s n
    r + (r <<< (s*2^n))

theorem copies_mul (s n : ℕ) : copies s n * ones s = ones (s*2^n) := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    simp only [copies,Nat.shiftLeft_eq,pow_succ,← mul_assoc]
    rw [mul_comm (s*2^n) 2,two_ones,← ih]
    ring

theorem copies_eq (hs : 0 < s) (n : ℕ) : copies s n = ones (s*2^n) / ones s := by
  rw [← copies_mul,Nat.mul_div_cancel]
  rw [ones_eq]
  exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))

noncomputable def stripes : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 0
  | s, n+1, 0 => copies (2*s) n * (ones s <<< s)
  | s, n+1, j+1 => stripes (2*s) n j

theorem stripes_eq (hs : 0 < s) (n j : ℕ) : stripes s n j = mask s n j := by
  induction n generalizing s j with
  | zero => rw [stripes,mask]
  | succ n ih =>
    cases j with
    | zero => rw [stripes,mask,copies_eq (by positivity)]
    | succ j => rw [stripes,mask,ih (by positivity)]

noncomputable def negMask (s n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => negMask s n j ^^^ stripes s n j

theorem negMask_eq (hs : 0 < s) (n j : ℕ) : negMask s n j = odd s n j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [negMask,odd,ih,stripes_eq hs]

theorem all_eq (hs : 0 < s) (n : ℕ) : full s n = ones (s*2^n) := by
  rw [full,broadcast,show (2:ℕ)^s-1 = ones s from (ones_eq s).symm]
  change ones (s*2^n) / ones s * ones s = _
  rw [← copies_eq hs,copies_mul]


end
end Theory.KitaevCut.CutBits
