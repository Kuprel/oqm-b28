import CascadeHeight

/-!
# One grid step for the clipped logarithm
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cascade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

theorem step_parabola (ha : 0 < a) (h : 0 ≤ b-a) (hl : ((n:ℝ)+1)*(b-a) ≤ 1)
    (hu : Good (D b n) u s) :
    (signed n a)^2 ≤ s^2 - 2*(b-a)*s*(u ⬝ᵥ (direction n *ᵥ u)) + (b-a) := by
  linarith only [parabola ha hu, mul_le_mul_of_nonneg_right hl h]

theorem log_move (hz : 9 ≤ z) (hc : 0 ≤ c)
    (h : (signed n a)^2 ≤ (1+c)*max z ((signed n b)^2)) :
    height n z a - height n z b ≤ c := by
  let V := max z ((signed n b)^2)
  have hz' : 0 < z := by linarith
  have hv : 0 < V := lt_max_of_lt_left hz'
  have h1 : 0 < max z ((signed n a)^2) := lt_max_of_lt_left hz'
  have h2 : max z ((signed n a)^2) ≤ (1+c)*V := by
    apply max_le _ h
    exact (le_max_left _ _).trans (le_mul_of_one_le_left hv.le (by linarith))
  rw [height,height,← Real.log_div h1.ne' hv.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos h1 hv)).trans ?_
  exact sub_le_iff_le_add.mpr (((div_le_iff₀ hv).mpr h2).trans_eq (add_comm _ _))

theorem ordinary_drop (ha : 0 < a) (h : 0 ≤ b-a) (hl : ((n:ℝ)+1)*(b-a) ≤ 1)
    (hu : Good (D b n) u (signed n b)) (hz : 9 ≤ z) (hK : 0 ≤ K)
    (hs : 0 ≤ signed n b) (hw : -K*signed n b ≤ u ⬝ᵥ (direction n *ᵥ u)) :
    height n z a - height n z b ≤ (1+2*K)*(b-a) := by
  apply log_move hz (by positivity)
  let V := max z ((signed n b)^2)
  have hv : 1 ≤ V := (show 1 ≤ z by linarith).trans (le_max_left _ _)
  have hc : (signed n b)^2 ≤ V := le_max_right _ _
  linarith only [step_parabola ha h hl hu,hc,
    mul_le_mul_of_nonneg_left hw (mul_nonneg h hs),mul_le_mul_of_nonneg_left hv h,
    mul_le_mul_of_nonneg_left hc (mul_nonneg hK h)]

theorem general_drop (ha : 0 < a) (h : 0 ≤ b-a) (hl : ((n:ℝ)+1)*(b-a) ≤ 1)
    (hz : 9 ≤ z) (he : (n:ℝ)+1 ≤ z * Real.exp g ^ 2) :
    height n z a - height n z b ≤ (1+2*Real.exp g)*(b-a) := by
  obtain ⟨u,hu⟩ := witness n (ha.trans_le (sub_nonneg.mp h))
  apply log_move hz (by positivity)
  let V := max z ((signed n b)^2)
  have hv : 1 ≤ V := (show 1 ≤ z by linarith).trans (le_max_left _ _)
  have hc : (signed n b)^2 ≤ V := le_max_right _ _
  have he' : weight n ≤ √z * Real.exp g := by
    have hp : 0 ≤ z := by linarith
    apply (sq_le_sq₀ (weight_pos n).le (by positivity)).mp
    rw [weight_sq,mul_pow,Real.sq_sqrt hp]
    exact he
  have hx : |signed n b| * √z ≤ V := by
    have hp : 0 ≤ z := by linarith
    linarith only [sq_nonneg (|signed n b|-√z),sq_abs (signed n b),Real.sq_sqrt hp,
      show z ≤ V from le_max_left _ _,hc]
  have hy : -(signed n b * (u ⬝ᵥ (direction n *ᵥ u))) ≤ V*Real.exp g := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ((direction_bound hu.unit).trans he') (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (Real.exp_pos g).le
  linarith only [step_parabola ha h hl hu,hc,mul_le_mul_of_nonneg_left hy h,
    mul_le_mul_of_nonneg_left hv h]

end
end Theory.KitaevCut.Cascade
