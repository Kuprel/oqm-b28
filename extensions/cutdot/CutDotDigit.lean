import CutBlocksRoot

/-!
# Extracting the middle coefficient of a signed product
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

namespace Theory.KitaevCut.CutDot
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits
noncomputable section

variable {n j k i s r m l c : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

def radix : ℤ := 2^width
def halfBase : ℤ := 2^351

def readSlot (Q z : ℤ) : ℤ :=
  ((2*z+Q)/(2*Q) + halfBase) % radix - halfBase

def near (Q A z y : ℤ) : Prop :=
  ∃ w : ℤ, radix * |z - Q * (y + w * radix)| ≤ A * Q

theorem recover {Q A z y : ℤ} (hQ : 0 < Q) (ha : 2*A < radix) (hy : |y| < halfBase)
    (h : near Q A z y) : readSlot Q z = y := by
  have hb : 0 < radix := by decide
  have eq : radix = 2 * halfBase := by decide
  obtain ⟨w,hw⟩ := h
  let f := y + w * radix
  have small : 2 * |z-Q*f| < Q := by
    apply lt_of_mul_lt_mul_left _ hb.le
    dsimp [f]
    linarith only [hw,mul_lt_mul_of_pos_right ha hQ]
  have hd : (2*z+Q)/(2*Q) = f := by
    refine le_antisymm ?_ ((Int.le_ediv_iff_mul_le (by omega : 0 < 2*Q)).mpr ?_)
    · apply Int.le_of_lt_add_one
      rw [Int.ediv_lt_iff_lt_mul (by omega : 0 < 2*Q)]
      linarith only [small,le_abs_self (z-Q*f)]
    · linarith only [small,neg_le_abs (z-Q*f)]
  have hf : f + halfBase = y + halfBase + w * radix := by unfold f;ring
  rw [abs_lt] at hy
  rw [readSlot,hd,hf,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem count (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  induction n with
  | zero => exact Fintype.card_unit
  | succ n ih =>
    change Fintype.card (Cube n ⊕ Cube n) = _
    rw [Fintype.card_sum,ih,pow_succ];omega

theorem collect {Q A : ℤ} {z y : Cube n → ℤ} (h : ∀ x, near Q A (z x) (y x)) :
    near Q ((2:ℤ)^n*A) (∑ x, z x) (∑ x, y x) := by
  unfold near at *
  choose w hw using h
  refine ⟨∑ x, w x,?_⟩
  rw [sum_mul,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by decide : 0 ≤ radix))
  rw [mul_sum]
  apply le_trans (sum_le_sum (fun x _ => hw x))
  simp only [sum_const, card_univ,count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end
end Theory.KitaevCut.CutDot
