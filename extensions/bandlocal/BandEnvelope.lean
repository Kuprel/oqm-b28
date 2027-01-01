import BandScale

/-!
# One integrable majorant for all lengths and all coefficients
-/

set_option autoImplicit false
set_option maxHeartbeats 480000
namespace Theory.KitaevCut.Band
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory
variable {x y w d g M θ : ℝ} {l : ℕ}

def roof (c M d y : ℝ) := (M+|d| * M) * (1+(Real.sqrt c*y)^2)⁻¹

theorem roof_integrable (hc : 0 < c) (M d : ℝ) : Integrable (roof c M d) volume :=
  (integrable_inv_one_add_mul_sq (Real.sqrt_pos.mpr hc).ne').const_mul _

theorem sample_bound (hn : 0 < n) (ht : 0 < t) (d : ℝ) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ k i : ℕ, ∀ θ : ℝ, |θ| ≤ π →
      ‖sample n k i d t θ‖ ≤ (M+|d| * M) * PairDecay.kernel c k θ := by
  obtain ⟨c,M,hc,hM,h⟩ := arc hn ht
  refine ⟨c,M,hc,hM,fun k i θ hθ => ?_⟩
  obtain ⟨h1,h2⟩ := (h k).1 _ hθ
  have h3 := ((h k).2 _ hθ).2
  rw [map_zero,sub_zero] at h3
  have hg := growth_pos ht n
  rw [sample,norm_mul,norm_mul,norm_pow,norm_pow,ray_norm,one_pow,mul_one,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg hg.le,inv_pow,inv_mul_eq_div,
    div_le_iff₀ (pow_pos hg _),signedVal]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (add_le_add h2 (mul_le_mul_of_nonneg_left h3 (abs_nonneg d))).trans
  have hx := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (power_kernel hc h1 k) (show 0 ≤ M+|d| * M by positivity))
    (pow_pos hg (2*k)).le
  exact le_trans (le_of_eq (by ring)) hx

theorem kernel_scale (hc : 0 < c) (hk : 0 < k) (y : ℝ) :
    PairDecay.kernel c k (angle y k) = (1+(Real.sqrt c*y)^2)⁻¹ := by
  rw [kernel_eq hc.le,angle,mul_pow,mul_pow,Real.sq_sqrt hc.le,
    show (k:ℝ)*(c*(y^2*Saddle.step k^2)) = c*y^2*((k:ℝ)*Saddle.step k^2) by ring,
    scale_real hk,mul_one]

theorem wide_bound (hn : 0 < n) (ht : 0 < t) (d : ℝ) :
    ∃ f : ℝ → ℝ, Integrable f volume ∧ ∀ k i : ℕ, ∀ y : ℝ, ‖wide n k i d t y‖ ≤ f y := by
  obtain ⟨c,M,hc,hM,h⟩ := sample_bound hn ht d
  refine ⟨roof c M d,roof_integrable hc M d,fun k i y => ?_⟩
  unfold wide
  by_cases hy : y ∈ window k
  · have hk : 0 < k := by
      by_contra! h
      obtain rfl := Nat.eq_zero_of_le_zero h
      simp [window,extent] at hy
    rw [Set.indicator_of_mem hy,roof,← kernel_scale hc hk]
    exact h _ _ _ (angle_le hk hy)
  rw [Set.indicator_of_notMem hy,norm_zero,roof]
  positivity

end
end Theory.KitaevCut.Band
