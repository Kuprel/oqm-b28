import LightWalkCube

/-! A norm estimate for a single step between two functions of small sets. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.LightWalk
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q : ℝ}

theorem cube_pair (hr : 0 < r) (f g : Mask n → ℝ) (hf : light r f) (hg : light r g) :
    (∑ S, ∑ v, 2 * f S * g (swapBit S (v+1))) ≤ 2*(n+3:ℕ)*r * (size f + size g) := by
  rw [Finset.sum_comm,mul_add]
  refine le_trans (Finset.sum_le_sum fun v _ => swap_pair hr f g (v+1)) ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  exact add_le_add (cube_sum hr f hf) (cube_sum hr g hg)

theorem motion_pair (ha : 0 ≤ a) (ha' : a ≤ 1) (f g : Mask n → ℝ) (v : Site n) :
    ∑ S, 2 * f S * (weight a S v * g (motion v S)) ≤ size f + size g := by
  have he : (∑ S, g (motion v S)^2) = size g :=
    Equiv.sum_comp ((motion_twice v).toPerm _) (fun S => g S ^ 2)
  rw [← he,size,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  have hw := weight_nonneg ha S v
  have hb := weight_bound ha' S v
  nlinarith only [mul_nonneg hw (sq_nonneg (f S-g (motion v S))),
    mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (sq_nonneg (f S)) (sq_nonneg (g (motion v S))))]

def rate (n : ℕ) (z r : ℝ) : ℝ := ((n+3:ℕ):ℝ)*(1+2*z*r)

theorem form (ha : 0 ≤ a) (ha' : a ≤ 1) (hz : 0 ≤ z) (hr : 0 < r)
    (f g : Mask n → ℝ) (hf : light r f) (hg : light r g) :
    ∑ S, 2 * f S * stepMask a z g S ≤ rate n z r * (size f + size g) := by
  have h1 : (∑ S, ∑ v, 2*f S*(weight a S v * g (motion v S))) ≤
      ((n+3:ℕ):ℝ)*(size f+size g) := by
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun v _ => motion_pair ha ha' f g v) ?_
    simp [mul_add]
  have h2 := mul_le_mul_of_nonneg_left (cube_pair hr f g hf hg) hz
  have hx (S : Mask n) (v : Site n) : 2*f S*(z*g (swapBit S (v+1))) =
      z*(2*f S*g (swapBit S (v+1))) := by ring
  simp only [stepMask,Finset.mul_sum,mul_add,hx,Finset.sum_add_distrib]
  simp only [Finset.mul_sum] at h2
  unfold rate
  linarith only [h1,h2]

theorem light_multiple (c : ℝ) (f : Mask n → ℝ) (hf : light r f) :
    light r (fun S => c * f S) := by
  intro S hS
  exact hf S (fun he => hS (by simp [he]))

theorem advance (ha : 0 ≤ a) (ha' : a ≤ 1) (hz : 0 ≤ z) (hr : 0 < r)
    (f g : Mask n → ℝ) (hf : light r f) (hg : light r g) (he : f = stepMask a z g) :
    size f ≤ rate n z r ^ 2 * size g := by
  have h := form ha ha' hz hr f (fun S => rate n z r * g S) hf (light_multiple _ _ hg)
  have h1 : size (fun S => rate n z r * g S) = rate n z r ^ 2 * size g := by
    simp only [size,mul_pow,Finset.mul_sum]
  have hh (S : Mask n) : stepMask a z (fun T => rate n z r * g T) S = rate n z r * f S := by
    rw [he,stepMask,stepMask,Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h2 : ∑ S, 2 * f S * stepMask a z (fun T => rate n z r * g T) S = 2 * rate n z r * size f := by
    simp only [hh,size,Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h1,h2] at h
  have hpos : 0 < rate n z r := by unfold rate; positivity
  apply le_of_mul_le_mul_left _ hpos
  linarith only [h]

end
end Theory.KitaevPauli.Ring.LightWalk
