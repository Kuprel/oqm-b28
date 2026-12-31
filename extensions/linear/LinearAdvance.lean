import LinearMass

/-!
# A positive initial interval proportional to the number of bits
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LinearPass
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Reach
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

theorem budget (ht : 0 < t) (ht' : t ≤ 1) (hu : Good (D t n) u 0)
    (hK : Bounded u K) (hm : 12*K*m ≤ scale n t) (hk : k ≤ m) :
    (scale n t - 12*K*m)*flow t 0 u - 40*K*m*mass t 0 u ≤
      (scale n t - 12*K*m)*flow t k u - 40*K*((m:ℝ)-k)*mass t k u := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply (ih (by omega)).trans
    have hp := scale_pos ht n
    rw [← mul_le_mul_iff_right₀ hp,Nat.cast_succ]
    have h1 := mul_le_mul_of_nonneg_left (drop ht ht' hu hK k) (sub_nonneg.mpr hm)
    have h2 : 0 ≤ (m:ℝ)-((k:ℝ)+1) := sub_nonneg.mpr (by exact_mod_cast hk)
    have h3 := zero_le_one.trans hK.1
    have h4 := mass_nonneg ht hu k
    have h5 := mul_le_mul_of_nonneg_left (mass_step ht ht' hu hK k)
      (mul_nonneg (show 0 ≤ 40*K by positivity) h2)
    linarith only [h1,h5,show 0 ≤ K^2 * ((k:ℝ)+1)*mass t k u by positivity]

theorem initial_positive (ht : 0 < t) (ht' : t ≤ 1) (hu : Good (D t n) u 0)
    (hK : Bounded u K) (hm : 13*K*m ≤ t*n) :
    0 < flow t m u := by
  have hv := hu.pos (site ht n).neg (site ht n).conn (vac n)
  have hp : 4*(n:ℝ) < scale n t := by
    rw [scale_eq]
    nlinarith only [sq_nonneg (t-1),show 0 ≤ (n:ℝ)*t by positivity,
      show 0 ≤ (n:ℝ)*t^2 by positivity]
  have h0 := zero_le_one.trans hK.1
  have h1 := mul_le_mul_of_nonneg_right ht' (show 0 ≤ K*m by positivity)
  have h2 : 0 < t*(scale n t - 12*K*m) - 40*K*m := by
    linarith only [mul_lt_mul_of_pos_left hp ht,hm,h1]
  have h3 : 0 < scale n t - 12*K*m :=
    pos_of_mul_pos_right (by linarith only [h2,show 0 ≤ K*m by positivity] :
      0 < t * (scale n t - 12*K*m)) ht.le
  have e := budget ht ht' hu hK (sub_nonneg.mp h3.le) (le_refl m)
  rw [sub_self,mul_zero,zero_mul,sub_zero,flow_zero] at e
  have h4 := mass_zero hu
  have h5 := pos_of_mul_pos_right (h4.symm ▸ hv : 0 < t * mass t 0 u) ht.le
  rw [← h4] at e
  exact pos_of_mul_pos_right (lt_of_lt_of_le
    (by linarith only [mul_pos h2 h5]) e) h3.le

end
end Theory.KitaevCut.LinearPass
