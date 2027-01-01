import MovingSigned

/-!
# One integrable envelope in a neighborhood of the radius
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Moving
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

open Polynomial MeasureTheory

theorem sample_near (hn : 0 < n) (ht : 0 < p) (d : ℝ) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ t in 𝓝 p, ∀ k i : ℕ, ∀ θ : ℝ, |θ| ≤ π →
      ‖Band.sample n k i d t θ‖ ≤ (M+|d| * M) * PairDecay.kernel c k θ := by
  obtain ⟨c,M,hc,hM,h⟩ := arcs_near hn ht
  refine ⟨c,M,hc,hM,?_⟩
  filter_upwards [h,Ioi_mem_nhds ht] with t h ht k i θ hθ
  obtain ⟨h1,h2⟩ := (h k).1 _ hθ
  have h3 := ((h k).2 _ hθ).2
  rw [map_zero,sub_zero] at h3
  have hg := growth_pos ht n
  rw [Band.sample,norm_mul,norm_mul,norm_pow,norm_pow,ray_norm,one_pow,mul_one,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg hg.le,inv_pow,inv_mul_eq_div,
    div_le_iff₀ (pow_pos hg _),signedVal]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (add_le_add h2 (mul_le_mul_of_nonneg_left h3 (abs_nonneg d))).trans
  have hx := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (power_kernel hc h1 k) (show 0 ≤ M+|d| * M by positivity))
    (pow_pos hg (2*k)).le
  exact le_trans (le_of_eq (by ring)) hx

theorem wide_near (hn : 0 < n) (ht : 0 < p) (d : ℝ) :
    ∃ f : ℝ → ℝ, Integrable f volume ∧ ∀ᶠ t in 𝓝 p, ∀ k i : ℕ, ∀ y : ℝ, ‖wide n k i d t y‖ ≤ f y := by
  obtain ⟨c,M,hc,hM,h⟩ := sample_near hn ht d
  refine ⟨roof c M d,roof_integrable hc M d,?_⟩
  filter_upwards [h] with t h k i y
  unfold wide
  by_cases hy : y ∈ Band.window k
  · have hk : 0 < k := by
      by_contra! h
      obtain rfl := Nat.eq_zero_of_le_zero h
      simp [Band.window,extent] at hy
    rw [Set.indicator_of_mem hy,roof,← kernel_scale hc hk]
    exact h _ _ _ (angle_le hk hy)
  rw [Set.indicator_of_notMem hy,norm_zero,roof]
  positivity

end
end Theory.KitaevCut.Moving
