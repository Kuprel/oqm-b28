import ClusterTilt

/-!
# Exponential decay beats the coefficient threshold
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cluster
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ}

theorem beats (hx : 0 < x) (hxy : x < y) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)*(2*k+1) * ((k:ℝ)^2 * x^(2*k)) < y^(2*k) := by
  have hy := hx.trans hxy
  have hz := div_pos hx hy
  have hh := (div_lt_one hy).mpr hxy
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 4 (sq_nonneg (x/y))
    (pow_lt_one₀ hz.le hh (by decide : 2 ≠ 0))
  filter_upwards [ht.eventually (Iio_mem_nhds (show (0:ℝ) < 1/3 by norm_num)),
    eventually_ge_atTop 1] with k hk hk'
  change (k:ℝ)^4 * ((x/y)^2)^k < 1/3 at hk
  rw [← pow_mul,div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hy _)] at hk
  have h1 : (2:ℝ)*k+1 ≤ 3*k := by linarith [(show 1 ≤ (k:ℝ) by exact_mod_cast hk')]
  have hj := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (k:ℝ) by positivity)
  linarith only [hk,mul_le_mul_of_nonneg_right hj
    (show 0 ≤ (k:ℝ)^2 * x^(2*k) by positivity)]

theorem eventually_upper (ht : 0 < t) (n : ℕ) :
    ∀ᶠ k in atTop, put t (bothStarts n k) ≤ (k:ℝ) * (growth n t)^(2*k) := by
  obtain ⟨u,hu⟩ := witness n ht
  let w := odds u * record (project u)^2
  filter_upwards [(ratio_limit ht hu).eventually (Iio_mem_nhds (show w < w+1 by linarith)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (w+1))] with k hk hk'
  exact (div_le_iff₀ (pow_pos (growth_pos ht n) _)).mp
    (le_trans (le_of_lt hk) hk')

theorem eventually_term (ht : 0 < t) (n : ℕ) :
    ∀ᶠ k in atTop, ∀ i ≤ 2*k,
      ((chosenEmpty n k).coeff i:ℝ) * t^i ≤ (k:ℝ)^2 * (growth n t)^(2*k) := by
  filter_upwards [eventually_upper ht n] with k hk i hi
  rw [pow_two (k:ℝ),mul_assoc]
  exact (term_le ht.le hi).trans (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg k))

end
end Theory.KitaevCut.Cluster
