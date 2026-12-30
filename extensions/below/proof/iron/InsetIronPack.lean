import InsetGuardDot

/-!
# Packed signed rows

In a production test a single integer equality or range check applies
to a whole row of results. Signed coefficients are separated by 576
bits. The uniqueness lemma uses an explicit bound on the difference
in each coefficient, so a carry can never hide an error.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 2048
namespace Theory.KitaevCut.Inset.Machine.Iron
open Finset

def radix : ℕ := 2^576
def rep (n : ℕ) := (radix^n - 1)/(radix-1)
def digit (x i : ℕ) := (x >>> (576*i)) % radix
def pack (n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range n, f i * (radix:ℤ)^i

theorem rep_eq (n : ℕ) : rep n = ∑ i ∈ range n, radix^i := by
  symm
  apply Nat.eq_div_of_mul_eq_left (by decide : radix-1 ≠ 0)
  have h := geom_sum_mul (radix:ℤ) n
  zify [show 1 ≤ radix by decide,one_le_pow₀ (show 1 ≤ radix by decide) (n := n)]
  exact h

theorem rep_more (n : ℕ) : rep (n+1) = radix * rep n + 1 := by
  rw [rep_eq,rep_eq,sum_range_succ',Finset.mul_sum]
  simp only [pow_succ',pow_zero]

theorem pack_more (n : ℕ) (f : ℕ → ℤ) :
    pack (n+1) f = (radix:ℤ) * pack n (fun i => f (i+1)) + f 0 := by
  rw [pack,pack,sum_range_succ',Finset.mul_sum]
  simp only [pow_succ',pow_zero,mul_one,mul_left_comm (radix:ℤ)]

theorem pack_const (n : ℕ) (c : ℤ) : pack n (fun _ => c) = c * rep n := by
  simp only [pack,rep_eq,Nat.cast_sum,Nat.cast_pow,Finset.mul_sum]

theorem pack_add (n : ℕ) (f g : ℕ → ℤ) :
    pack n (fun i => f i + g i) = pack n f + pack n g := by
  simp only [pack,_root_.add_mul,Finset.sum_add_distrib]

theorem pack_sub (n : ℕ) (f g : ℕ → ℤ) :
    pack n (fun i => f i - g i) = pack n f - pack n g := by
  simp only [pack,_root_.sub_mul,Finset.sum_sub_distrib]

theorem pack_mul (n : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    pack n (fun i => c * f i) = c * pack n f := by
  simp only [pack,mul_assoc,Finset.mul_sum]

theorem pack_ext (n : ℕ) {f g : ℕ → ℤ} (he : ∀ i < n, f i = g i) : pack n f = pack n g :=
  Finset.sum_congr rfl (fun i hi => congrArg (· * (radix:ℤ)^i) (he i (mem_range.mp hi)))

theorem pack_unique {n : ℕ} {f g : ℕ → ℤ} (he : pack n f = pack n g)
    (hb : ∀ i < n, |f i - g i| < (radix:ℤ)) : ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [pack_more,pack_more] at he
    have hz : f 0 - g 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (radix:ℤ))
      · refine ⟨pack n (fun i => g (i+1)) - pack n (fun i => f (i+1)),?_⟩
        rw [_root_.mul_sub]
        omega
      · have ht := hb 0 (by omega)
        rw [Int.natAbs_natCast]
        exact_mod_cast (show ((f 0 - g 0).natAbs : ℤ) < radix by rwa [Int.natCast_natAbs])
    rw [sub_eq_zero.mp hz] at he
    have ht := mul_left_cancel₀ (by decide : (radix:ℤ) ≠ 0) (add_right_cancel he)
    rintro (_|i) hi
    · exact sub_eq_zero.mp hz
    · exact ih ht (fun k hk => hb _ (by omega)) i (by omega)

theorem digit_div (x i : ℕ) : digit x i = x/radix^i % radix := by
  rw [digit,Nat.shiftRight_eq_div_pow,radix,pow_mul]

theorem packed_digits {n x : ℕ} (h : x < radix^n) :
    pack n (digit x ·) = (x:ℤ) := by
  have he := Guard.unpack x radix n
  rw [Nat.mod_eq_of_lt h] at he
  simp only [pack,digit_div]
  rw [show (x:ℤ) = _ from congrArg (fun u : ℕ => (u:ℤ)) he]
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,mul_comm]

end Theory.KitaevCut.Inset.Machine.Iron
