import CutDotReverse

/-!
# Exact signed overlap via packed multiplication
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

namespace Theory.KitaevCut.CutDot
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits
noncomputable section

variable {n j k i s r m l c : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

theorem dot {v w : Cube n → ℤ} (hn : n ≤ 30) (ha : ∀ x y, |v x * w y| ≤ 2^226) :
    readSlot (place n) (backward v * ev width w) = ∑ x, v x * w x := by
  have h : (2:ℤ)^n ≤ 2^30 := pow_le_pow_right₀ (by norm_num) hn
  refine recover (pow_pos (show 0 < radix by decide) _)
    ?_ ?_ (multiply v w ha)
  · apply lt_of_le_of_lt _ (by decide : 2*((2:ℤ)^30*(2^30*2^226)) < radix)
    gcongr
  · apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
    apply lt_of_le_of_lt (sum_le_sum (fun x _ => ha x x))
    rw [sum_const,card_univ,count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by norm_num))
      (by decide : (2:ℤ)^30 * 2^226 < halfBase)

def takeSlot (n : ℕ) (z : ℤ) : ℤ :=
  let e := width*(2^n-1)
  let q : ℤ := ((1:ℕ) <<< e : ℕ)
  (((2*z+q) >>> (e+1)) + halfBase) % radix - halfBase

theorem same (n : ℕ) (z : ℤ) : takeSlot n z = readSlot (place n) z := by
  dsimp only [takeSlot,readSlot,place,radix]
  rw [Nat.shiftLeft_eq,one_mul,Int.shiftRight_eq_div_pow,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat,pow_succ,pow_mul,mul_comm _ (2:ℤ)]

def contract (n j k X Y : ℕ) : ℤ :=
  takeSlot n ((shuffle n X 0 n : ℤ) * signedPerm width n j k Y)

theorem bound (h : small width 112 (2^n) X = true) (x : Cube n) :
    |raw width n X x| ≤ 2^113 := by
  obtain ⟨h1,h2⟩ := raw_bound (by decide) h x
  rw [abs_of_nonneg h1]
  exact h2.le

theorem pair (hn : n ≤ 30) (hj : j ≤ n) (hk : k ≤ n)
    (hx : small width 112 (2^n) X = true) (hy : small width 112 (2^n) Y = true) :
    contract n j k X Y = ∑ x, raw width n X x * term (raw width n Y) j k x := by
  have hb := (small_true (by decide : 2*2^112 < 2^width) hx).1
  have hc := (small_true (by decide : 2*2^112 < 2^width) hy).1
  rw [contract,same,← reversed hb,← ev_term (by decide) hj hk hc]
  refine dot hn (fun x y => ?_)
  have ha : |CutBits.sign n j y| = 1 := by
    unfold CutBits.sign
    split <;> norm_num
  rw [abs_mul,term,abs_mul,ha,one_mul]
  exact mul_le_mul (bound hx x) (bound hy _) (abs_nonneg _) (by norm_num)

end
end Theory.KitaevCut.CutDot
