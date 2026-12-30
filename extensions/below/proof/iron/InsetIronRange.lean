import InsetIronPack

/-!
# A simultaneous range check for a row

The mask repeats the permitted low bits of each coefficient. Every
range check also verifies the full length and the lower endpoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 2048
namespace Theory.KitaevCut.Inset.Machine.Iron
open Finset

def mask (n c : ℕ) := c * rep n

theorem shift_and (x y k : ℕ) : (x &&& y) >>> k = x >>> k &&& y >>> k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight,Nat.testBit_and]

theorem digit_and (x y i : ℕ) : digit (x &&& y) i = digit x i &&& digit y i := by
  simp only [digit,radix,← Nat.and_two_pow_sub_one_eq_mod,shift_and]
  ac_rfl

theorem mask_valid {n c : ℕ} (hc : c < radix) : mask n c < radix^n := by
  have h := rep_eq n
  have he : rep n * (radix-1) = radix^n-1 := by
    rw [h]
    have z := geom_sum_mul (radix:ℤ) n
    zify [show 1 ≤ radix by decide,one_le_pow₀ (show 1 ≤ radix by decide) (n := n)]
    exact z
  rw [mask,mul_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left (rep n) (show c ≤ radix-1 by omega))
    (by rw [he]; have := pow_pos (show 0 < radix by decide) n; omega)

theorem digit_mask {n c i : ℕ} (hc : c < radix) (hi : i < n) : digit (mask n c) i = c := by
  have h : pack n (fun _ => (c:ℤ)) = pack n (fun i => (digit (mask n c) i:ℤ)) := by
    rw [pack_const,packed_digits (mask_valid hc),mask,Nat.cast_mul]
  have hg := pack_unique h (by
    intro k _
    have := Nat.mod_lt ((mask n c) >>> (576*k)) (show 0 < radix by decide)
    rw [abs_lt]
    unfold digit
    omega) i hi
  exact_mod_cast hg.symm

def valid (n c x : ℕ) := decide (x < radix^n) && decide (x &&& mask n c = x)

theorem range_ok {n c x : ℕ} (hc : c < radix) (h : valid n c x = true)
    (i : ℕ) (hi : i < n) : digit x i ≤ c := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  have h1 := h.2
  calc
    _ = digit (x &&& mask n c) i := congrArg (digit · i) h1.symm
    _ ≤ digit (mask n c) i := by rw [digit_and]; exact Nat.and_le_right
    _ = c := digit_mask hc hi

def tight (n r : ℕ) (z : ℤ) : Bool :=
  let y := z + (r:ℤ) * rep n
  decide (0 ≤ y) && valid n (2*r-1) y.toNat

theorem tight_ok {n r : ℕ} {f : ℕ → ℤ} (hr : 0 < r) (hb : 4*r ≤ radix)
    (hf : ∀ i < n, 4 * |f i| ≤ (radix:ℤ)) (h : tight n r (pack n f) = true) :
    ∀ i < n, |f i| ≤ (r:ℤ) := by
  let y := pack n f + (r:ℤ) * rep n
  change (decide (0 ≤ y) && valid n (2*r-1) y.toNat) = true at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  have hp : 0 ≤ y := h.1
  have ht := h.2
  have hl : y.toNat < radix^n := by simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ht; exact ht.1
  have hm := range_ok (by omega : 2*r-1 < radix) ht
  have he : pack n (fun i => f i + (r:ℤ)) =
      pack n (fun i => (digit y.toNat i:ℤ)) := by
    rw [pack_add,pack_const,packed_digits hl,
      Int.toNat_of_nonneg hp]
  have hu := pack_unique he (by
    intro k hk
    have hs := (abs_le.mp (show |f k| ≤ (radix:ℤ)/4 by have := hf k hk; omega))
    have := hm k hk
    rw [abs_lt]
    omega)
  intro i hi
  have := hu i hi
  have := hm i hi
  rw [abs_le]
  omega

end Theory.KitaevCut.Inset.Machine.Iron
