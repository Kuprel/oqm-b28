import CutDotDigit

/-!
# Signed dot products by a single integer multiplication
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

namespace Theory.KitaevCut.CutDot
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits
noncomputable section

variable {n j k i s r m l c : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

def place (n : ℕ) : ℤ := radix^(2^n-1)

def backward (v : Cube n → ℤ) : ℤ :=
  ∑ x, radix^(2^n-1-index n x) * v x

theorem entry {A b : ℤ} (hb : |b| ≤ A) (x y : Cube n) :
    near (place n) A (radix^(2^n-1-index n x) * radix^(index n y) * b)
      (if x = y then b else 0) := by
  have hb' : 0 ≤ A := (abs_nonneg _).trans hb
  have hp : 1 ≤ radix := by decide
  have a := index_lt x
  have hQ : 0 ≤ place n := pow_nonneg (show 0 ≤ radix by decide) _
  rw [← pow_add]
  rcases lt_trichotomy (index n x) (index n y) with h|h|h
  · rw [ite_eq_right (by intro he; subst y; omega),
      show 2^n-1-index n x+index n y = 2^n-1+(index n y-index n x-1)+1 by omega,
      pow_succ,pow_add]
    refine ⟨radix^(index n y-index n x-1)*b,?_⟩
    rw [show radix^(2^n-1)*radix^(index n y-index n x-1)*radix*b -
        place n * (0 + radix^(index n y-index n x-1)*b*radix) = 0 by unfold place;ring,
      abs_zero,mul_zero]
    exact mul_nonneg hb' hQ
  · have hx := index_injective n h
    subst y
    rw [ite_eq_left rfl,show 2^n-1-index n x+index n x = 2^n-1 by omega]
    refine ⟨0,?_⟩
    rw [zero_mul,add_zero,show radix^(2^n-1) = place n from rfl,sub_self,abs_zero,mul_zero]
    exact mul_nonneg hb' hQ
  · rw [ite_eq_right (by intro he; subst y; omega)]
    refine ⟨0,?_⟩
    rw [zero_mul,add_zero,mul_zero,sub_zero,abs_mul,
      abs_of_nonneg (pow_nonneg (show 0 ≤ radix by decide) _),← mul_assoc,
      ← pow_succ',mul_comm _ |b|]
    exact mul_le_mul hb (pow_le_pow_right₀ hp (by omega : 2^n-1-index n x+index n y+1 ≤ 2^n-1))
      (pow_nonneg (by decide : 0 ≤ radix) _) hb'

theorem multiply {A : ℤ} (v w : Cube n → ℤ) (ha : ∀ x y, |v x * w y| ≤ A) :
    near (place n) (2^n*(2^n*A)) (backward v * ev width w) (∑ x, v x*w x) := by
  rw [backward,ev,sum_mul]
  apply collect
  intro x
  rw [mul_sum]
  have h := collect (Q := place n) (A := A)
    (z := fun y => radix^(2^n-1-index n x) * v x * (((2:ℤ)^width)^index n y * w y))
    (y := fun y => if x = y then v x * w y else 0) (fun y => by
      rw [show radix^(2^n-1-index n x)*v x*(((2:ℤ)^width)^index n y*w y) =
        radix^(2^n-1-index n x)*radix^index n y*(v x*w y) by unfold radix;ring]
      exact entry (ha x y) x y)
  simpa only [sum_ite_eq,Finset.mem_univ,ite_true] using h

end
end Theory.KitaevCut.CutDot
