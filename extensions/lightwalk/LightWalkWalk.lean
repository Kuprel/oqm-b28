import LightWalkSite

/-! A walk on sets starting from the empty set. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.LightWalk
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q : ℝ}

def stepMask (a z : ℝ) (f : Mask n → ℝ) (S : Mask n) :=
  ∑ v : Site n, (weight a S v * f (motion v S) + z * f (swapBit S (v+1)))

noncomputable def evolve (a z : ℝ) (n : ℕ) : ℕ → Mask n → ℝ
  | 0, S => if S = ∅ then 1 else 0
  | k+1, S => stepMask a z (evolve a z n k) S

theorem weight_nonneg (ha : 0 ≤ a) (S : Mask n) (v : Site n) : 0 ≤ weight a S v := by
  unfold weight
  split <;> linarith

theorem weight_bound (ha : a ≤ 1) (S : Mask n) (v : Site n) : weight a S v ≤ 1 := by
  unfold weight
  split <;> linarith

theorem evolve_nonneg (ha : 0 ≤ a) (hz : 0 ≤ z) (n k : ℕ) (S : Mask n) :
    0 ≤ evolve a z n k S := by
  induction k generalizing S with
  | zero => rw [evolve]; split <;> norm_num
  | succ k ih =>
    rw [evolve,stepMask]
    exact Finset.sum_nonneg fun v _ => add_nonneg (mul_nonneg (weight_nonneg ha _ _) (ih _))
      (mul_nonneg hz (ih _))

theorem sparse (a z : ℝ) (S : Mask n) (hk : k < S.card) : evolve a z n k S = 0 := by
  induction k generalizing S with
  | zero =>
    rw [evolve,ite_eq_right]
    intro h
    simp [h] at hk
  | succ k ih =>
    rw [evolve,stepMask]
    refine Finset.sum_eq_zero fun v _ => ?_
    have h1 := motion_size v (motion v S)
    rw [motion_twice v S] at h1
    have h2 := swap_size (swapBit S (v+1)) (v+1)
    rw [show swapBit (swapBit S (v+1)) (v+1) = S from swap_twice _ _] at h2
    rw [ih _ (by omega),ih (swapBit S (v+1)) (by omega),mul_zero,mul_zero,add_zero]

theorem empty_lower (ha : 0 ≤ a) (hz : 0 ≤ z) (n k : ℕ) :
    ((n+3:ℕ):ℝ)^k ≤ evolve a z n k ∅ := by
  induction k with
  | zero => simp [evolve]
  | succ k ih =>
    have hl : (∑ _v : Site n, ((n+3:ℕ):ℝ)^k) = ((n+3:ℕ):ℝ)^(k+1) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ']
    rw [← hl,evolve,stepMask]
    refine Finset.sum_le_sum fun v _ => ?_
    have h : hit (∅ : Mask n) v := by simp [hit]
    simp only [motion,weight,h,ite_true,one_mul]
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg hz (evolve_nonneg ha hz _ _ _)))

end
end Theory.KitaevPauli.Ring.LightWalk
