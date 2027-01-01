import RiseBitsSign

/-!
# A uniform bound on the change of each overlap
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

namespace Theory.KitaevCut.RiseBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits CutDot
noncomputable section

variable {n j k i s r m l c : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

open Kink OneField ReflectCut BondMoment

variable {u v : V n} {q : ℝ}

theorem perturb {a b x y : ℝ} (ha : |a| ≤ 2^113) (hb : |b| ≤ 2^113)
    (hx : |x-a| ≤ 2^65) (hy : |y-b| ≤ 2^65) :
    |x*y - a*b| ≤ 2^180 := by
  have h : |y| ≤ (2:ℝ)^114 := by
    have hp := abs_add_le (y-b) b
    rw [sub_add_cancel] at hp
    linarith only [hp,hb,hy]
  rw [show x*y-a*b = (x-a)*y + a*(y-b) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  exact le_trans (add_le_add (mul_le_mul hx h (abs_nonneg _) (by norm_num))
    (mul_le_mul ha hy (abs_nonneg _) (by norm_num))) (by norm_num)

theorem error (hn : n ≤ 25) (hj : j ≤ n) (hu : ∀ x, |u x| ≤ 2^113)
    (he : ∀ x, |(v-u) x| ≤ 2^65) :
    |BondMoment.slope v j - BondMoment.slope u j| ≤ 2^205 := by
  rw [BondMoment.slope,BondMoment.slope,dotProduct,dotProduct,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hp (x : Cube n) :
      |v x * (spin n j *ᵥ v) x - u x * (spin n j *ᵥ u) x| ≤ 2^180 := by
    rw [at_flip hj,at_flip hj,show v x * ((CutBits.sign n j x:ℝ)*v (flip n j x)) -
          u x * ((CutBits.sign n j x:ℝ)*u (flip n j x)) =
        (CutBits.sign n j x:ℝ)*(v x*v (flip n j x)-u x*u (flip n j x)) by ring,
      abs_mul,unit_sign,one_mul]
    exact perturb (hu x) (hu _) (he x) (he _)
  apply le_trans (sum_le_sum (fun x _ => hp x))
  rw [sum_const,card_univ,CutDot.count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end
end Theory.KitaevCut.RiseBits
