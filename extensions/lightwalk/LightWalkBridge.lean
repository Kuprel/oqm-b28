import LightWalkForm

/-! Splitting the return at any intermediate step. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.LightWalk
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q : ℝ}

theorem weight_motion (a : ℝ) (v : Site n) (S : Mask n) :
    weight a (motion v S) v = weight a S v := by
  unfold motion
  split
  · rfl
  · simp only [weight,hit_swap]

theorem step_exchange (a z : ℝ) (f g : Mask n → ℝ) :
    ∑ S, stepMask a z f S * g S = ∑ S, f S * stepMask a z g S := by
  simp only [stepMask,Finset.sum_mul,Finset.mul_sum,add_mul,mul_add]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun S v =>
    f S * (weight a S v * g (motion v S)) + f S * (z * g (swapBit S (v+1))))]
  refine Finset.sum_congr rfl fun v _ => ?_
  let U := fun S => weight a S v * f (motion v S) * g S
  let V := fun S => z * f (swapBit S (v+1)) * g S
  have hu : (∑ S, U (motion v S)) = ∑ S, U S :=
    Equiv.sum_comp ((motion_twice v).toPerm _) U
  have hv : (∑ S, V (swapBit S (v+1))) = ∑ S, V S :=
    Equiv.sum_comp ((swap_twice (v+1)).toPerm _) V
  rw [Finset.sum_add_distrib,← hu,← hv,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold U V
  rw [weight_motion,motion_twice v S,show swapBit (swapBit S (v+1)) (v+1) = S from swap_twice _ _]
  ring

theorem bridge (a z : ℝ) (n i j : ℕ) :
    evolve a z n (i+j) ∅ = ∑ S, evolve a z n i S * evolve a z n j S := by
  induction i generalizing j with
  | zero => simp [evolve]
  | succ i ih =>
    rw [show i+1+j = i+(j+1) by omega,ih]
    simp only [evolve]
    exact (step_exchange a z _ _).symm

theorem evolve_light (a z : ℝ) (hk : (k:ℝ) ≤ r^2*(n+3:ℕ)) :
    light r (evolve a z n k) := by
  intro S hS
  have h : S.card ≤ k := le_of_not_gt (fun e => hS (sparse a z S e))
  exact (Nat.cast_le.mpr h).trans hk

theorem size_bound (ha : 0 ≤ a) (ha' : a ≤ 1) (hz : 0 ≤ z) (hr : 0 < r)
    (hk : (k:ℝ) ≤ r^2*(n+3:ℕ)) :
    size (evolve a z n k) ≤ (rate n z r ^ k)^2 := by
  induction k with
  | zero => simp [size,evolve]
  | succ k ih =>
    have hl := (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ k)).trans hk
    refine (advance ha ha' hz hr _ _ (evolve_light _ _ hk) (evolve_light _ _ hl)
      (by funext S; rw [evolve])).trans ?_
    rw [pow_succ' (rate n z r) k,mul_pow]
    exact mul_le_mul_of_nonneg_left (ih hl) (sq_nonneg _)

theorem empty_upper (ha : 0 ≤ a) (ha' : a ≤ 1) (hz : 0 ≤ z) (hr : 0 < r)
    (hk : k ≤ 2*m) (hm : (m:ℝ) ≤ r^2*(n+3:ℕ)) :
    evolve a z n k ∅ ≤ rate n z r ^ k := by
  obtain ⟨i,j,hi,hj,rfl⟩ : ∃ i j, i ≤ m ∧ j ≤ m ∧ k=i+j :=
    ⟨k/2,k-k/2,by omega,by omega,by omega⟩
  let f := evolve a z n i
  let g := evolve a z n j
  have hx : (∑ S, f S * g S)^2 ≤ size f * size g :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hu : size f ≤ (rate n z r ^ i)^2 :=
    size_bound ha ha' hz hr ((Nat.cast_le.mpr hi).trans hm)
  have hv : size g ≤ (rate n z r ^ j)^2 :=
    size_bound ha ha' hz hr ((Nat.cast_le.mpr hj).trans hm)
  have hh := hx.trans (mul_le_mul hu hv (Finset.sum_nonneg fun S _ => sq_nonneg _) (sq_nonneg _))
  rw [bridge,pow_add]
  apply le_of_sq_le_sq _ (by unfold rate; positivity)
  rw [mul_pow]
  exact hh

end
end Theory.KitaevPauli.Ring.LightWalk
