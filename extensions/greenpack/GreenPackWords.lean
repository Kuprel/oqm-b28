import GreenTableMake

/-!
# Binary words for the occupied sites
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

def readBit (w : ℕ) (j : Fin N) : Fin 2 := if w.testBit j.val then 0 else 1

def digitsOf (N w : ℕ) : Bits N := readBit w

def encode (x : Bits N) : ℕ :=
  pk 1 (fun i => if h : i < N then if x ⟨i,h⟩ = 0 then 1 else 0 else 0) N

theorem enc_lt (x : Bits N) : encode x < 2^N := by
  have h : encode x < 2^(1*N) := pk_lt (fun i hi => by
    simp only [dite_eq_left hi]
    split <;> decide)
  simpa using h

theorem digit_bit (w j : ℕ) : dig 1 w j = if w.testBit j then 1 else 0 := by
  rw [dig_eq,one_mul,pow_one,Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split <;> omega

theorem decode (x : Bits N) : digitsOf N (encode x) = x := by
  funext j
  have he : dig 1 (encode x) j.val = if x j = 0 then 1 else 0 := by
    unfold encode
    rw [dig_pk _ j.isLt,dite_eq_left j.isLt]
    intro i hi
    simp only [dite_eq_left hi]
    split <;> decide
  rw [digit_bit] at he
  rw [digitsOf,readBit]
  by_cases h : x j = 0
  · simpa [h] using he
  · have hp : x j = 1 := by omega
    simp [hp] at he
    simp [hp,he]

theorem enc_digits {w : ℕ} (hw : w < 2^N) : encode (digitsOf N w) = w := by
  refine Eq.trans ?_ (unpack (s := 1) w N (by simpa using hw))
  rw [encode,pk,pk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dite_eq_left (Finset.mem_range.mp hi),digitsOf,readBit,digit_bit]
  split <;> simp

def toggle (w : ℕ) (j : Fin N) := w ^^^ 2^j.val

theorem flip_digits (w : ℕ) (j : Fin N) :
    flip j (digitsOf N w) = digitsOf N (toggle w j) := by
  funext i
  simp only [flip,digitsOf,readBit,toggle,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i = j
  · subst i
    cases w.testBit j.val <;> simp
  · have hz : j.val ≠ i.val := fun e => h (Fin.ext e.symm)
    simp [hz,h]

theorem toggle_lt {w : ℕ} (hw : w < 2^N) (j : Fin N) : toggle w j < 2^N :=
  Nat.xor_lt_two_pow hw (Nat.pow_lt_pow_right (by decide) j.isLt)

variable [NeZero N]

def neighbor (w : ℕ) (j : Fin N) := toggle (toggle w (j+1)) (j+1+1)

theorem neighbor_code {w : ℕ} (hw : w < 2^N) (j : Fin N) :
    encode (pairFlip (j+1) (digitsOf N w)) = neighbor w j := by
  rw [pairFlip,flip_digits,flip_digits,enc_digits (toggle_lt (toggle_lt hw _) _)]
  rfl

end
end Theory.KitaevPauli.Ring.GreenPack
