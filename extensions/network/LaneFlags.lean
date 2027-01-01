import LaneTurn

/-!
# Testing all lanes for small input or large output
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def fill (n w : ℕ) := (pack n (fun _ => (w:ℤ))).toNat

theorem fill_digit {w : ℕ} (hw : w < radix) (i : Cube n) :
    digit n (fill n w) i = w := by
  apply Int.ofNat_inj.mp
  exact recover (fun _ => (w:ℤ)) (fun _ => by omega) i

theorem digit_and (x y : ℕ) (i : Cube n) :
    digit n (x &&& y) i = digit n x i &&& digit n y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit,Nat.testBit_and,Nat.testBit_shiftRight]
  cases (2^64-1:ℕ).testBit j <;> simp

def small (n r : ℕ) := decide (r < size n) && decide (r &&& (fill n (2^39-1)) = r)

theorem small_entry {x : ℕ} (h : small n x = true) (i : Cube n) :
    x < size n ∧ digit n x i ≤ 10000000000000 := by
  rw [small,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  have he := congrArg (fun y => digit n y i) h.2
  rw [digit_and,fill_digit (by decide : 2^39-1 < radix),Nat.and_two_pow_sub_one_eq_mod] at he
  have hh := Nat.mod_lt (digit n x i) (by decide : 0 < 2^39)
  rw [he] at hh
  exact ⟨h.1,hh.le.trans (by decide)⟩

def litFlags (n r : ℕ) := decide (r &&& (fill n bias) = fill n bias)

theorem lit_entry {x : ℕ} (h : litFlags n x = true) (i : Cube n) :
    bias ≤ digit n x i := by
  rw [litFlags,decide_eq_true_eq] at h
  have he := congrArg (fun y => digit n y i) h
  rw [digit_and,fill_digit (by decide : bias < radix)] at he
  rw [← he]
  exact Nat.and_le_left

theorem pack_full (n : ℕ) :
    pack n (fun _ => (radix:ℤ) - 1) = (size n:ℤ)-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack_succ,ih,size_next,Nat.cast_mul]
    ring

end
end Theory.KitaevCut.Lane
