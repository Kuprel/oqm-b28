import CrowdingUniform

/-!
# One coefficient cannot explain excess at widely separated couplings
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Crowding
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

variable {l : ℕ}

theorem heavy_product (hx : 0 < x) (hy : 0 < y) (hx' : Heavy n k i (x^2))
    (hy' : Heavy n k i (y^2)) :
    (growth n (x^2) * growth n (y^2))^(2*k) ≤
      ((k:ℝ)*(2*k+1)*(((chosenEmpty n k).coeff i:ℝ)*(x*y)^i))^2 := by
  have hu := growth_pos (sq_pos_of_pos hy) n
  have hv := mul_le_mul hx' hy' (by positivity) (by positivity)
  rw [mul_pow]
  apply hv.trans_eq
  rw [mul_pow,pow_right_comm x,pow_right_comm y]
  ring

theorem heavy_cap (hk : 3 ≤ k) (ht : 0 < t) (hi : i ≤ 2*k) (h : Sized n k l t) :
    ((k:ℝ)*(2*k+1)*(((chosenEmpty n k).coeff i:ℝ)*t^i))^2 ≤
      (k:ℝ)^12 * ((growth n t)^2)^(2*k) := by
  have hp := growth_pos ht n
  have hb := (term_le (n:=n) ht.le hi).trans
    (mul_le_mul_of_nonneg_left h.2.1 (Nat.cast_nonneg _))
  have h1 : 2*(k:ℝ)+1 ≤ (k:ℝ)^3 := by
    have h3 : 3 ≤ (k:ℝ) := by exact_mod_cast hk
    nlinarith only [h3,sq_nonneg ((k:ℝ)-2),
      mul_le_mul_of_nonneg_right h3 (sq_nonneg (k:ℝ))]
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) hb
    (by positivity) (by positivity)
  apply (pow_le_pow_left₀ (by positivity) h2 2).trans_eq
  rw [pow_right_comm (growth n t)]
  ring

theorem collision (hk : 3 ≤ k) (hi : i ≤ 2*k) (hx : 0 < x) (hy : 0 < y)
    (hx' : Heavy n k i (x^2)) (hy' : Heavy n k i (y^2)) (h : Sized n k l (x*y))
    (hd : 0 ≤ d) (hb : (1+d) * (growth n (x*y))^2 ≤
      growth n (x^2) * growth n (y^2)) :
    (1+d)^(2*k) ≤ (k:ℝ)^12 := by
  have hp := growth_pos (mul_pos hx hy) n
  have hu := ((pow_le_pow_left₀ (by positivity) hb (2*k)).trans
    (heavy_product hx hy hx' hy')).trans (heavy_cap hk (mul_pos hx hy) hi h)
  rw [mul_pow] at hu
  exact le_of_mul_le_mul_right hu (by positivity)

theorem gap_cost (hk : 3 ≤ k) (hd : 0 < d) (hz : 1 ≤ z)
    (h : (1+d/z)^(2*k) ≤ (k:ℝ)^12) :
    (k:ℝ) ≤ (6*(1+d)/d)*z*Real.log k := by
  have hz' := zero_lt_one.trans_le hz
  have hk' : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_pow] at hl
  push_cast at hl
  have he := Real.one_sub_inv_le_log_of_pos (show 0 < 1+d/z by positivity)
  have hi : 1-(1+d/z)⁻¹ = d/(z+d) := by field_simp; ring
  rw [hi] at he
  have h3 : (k:ℝ)*d/(z+d) ≤ 6*Real.log k := by
    rw [mul_div_assoc]
    linarith only [hl,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)]
  rw [div_le_iff₀ (by positivity : 0 < z+d)] at h3
  have h4 : z+d ≤ (1+d)*z := by nlinarith only [hd,hz]
  have h5 := h3.trans (mul_le_mul_of_nonneg_left h4
    (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hk']))))
  field_simp
  linarith only [h5]

end
end Theory.KitaevCut.Crowding
