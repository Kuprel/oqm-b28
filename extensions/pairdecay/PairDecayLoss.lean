import PairDecayEnvelope

/-!
# A loss in one entry yields a uniform contraction
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PairDecay
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {U V : Matrix ι ι ℂ} {u : ι → ℝ} {x y : ι → ℂ}
    {A B R M L δ f g : ℝ} {l : ℕ} {o : ι}

theorem one_short {F G : ι → ℝ} (o : ι) (h : ∀ i, F i ≤ G i)
    (hd : F o + δ ≤ G o) : (∑ i, F i) + δ ≤ ∑ i, G i := by
  have he : ∀ i, F i + (if i = o then δ else 0) ≤ G i := by
    intro i
    split
    · subst i; exact hd
    simpa using h i
  simpa [Finset.sum_add_distrib] using Finset.sum_le_sum
    (s:=Finset.univ) (fun i _ => he i)

omit [DecidableEq ι] in
theorem spread (hu : ∀ i, 0 < u i) (ho : ∀ i, 0 < P i o) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ * u i ≤ P i o * u o := by
  obtain ⟨L,hL,he⟩ := bounded (fun i => mul_pos (ho i) (hu o)) u
  refine ⟨L⁻¹,inv_pos.mpr hL,fun i => ?_⟩
  exact (inv_mul_le_iff₀ hL).mpr (he i)

theorem row_loss (h : Controls P U) (hp : P *ᵥ u = u) (hx : Dom u A x)
    (ho : ‖x o‖ + M ≤ A * u o) (i : ι) :
    ‖(U *ᵥ x) i‖ + P i o * M ≤ A * u i := by
  have hf : ∀ j, ‖U i j * x j‖ ≤ P i j * (A * u j) := by
    intro j
    rw [norm_mul]
    exact mul_le_mul (h i j) (hx j) (norm_nonneg _) (nonneg h _ _)
  have hd : ‖U i o * x o‖ + P i o * M ≤ P i o * (A * u o) := by
    rw [norm_mul]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right (h i o) (norm_nonneg _)) _).trans
      (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left ho (nonneg h _ _))
  have hh := one_short o hf hd
  simp_rw [mul_left_comm (P i _) A] at hh
  rw [← Finset.mul_sum,← dotProduct,← Matrix.mulVec,hp] at hh
  exact (add_le_add_left (norm_sum_le _ _) _).trans hh

theorem at_site (h : Controls P U) (hp : P *ᵥ u = u) (hx : Dom u A x)
    (hA : 0 ≤ A) (hu : ∀ i, 0 < u i) (ho : ‖U o o‖ + δ ≤ P o o) :
    ‖(U *ᵥ x) o‖ + A*δ*u o ≤ A * u o := by
  have hf : ∀ j, ‖U o j * x j‖ ≤ P o j * (A * u j) := by
    intro j
    rw [norm_mul]
    exact mul_le_mul (h o j) (hx j) (norm_nonneg _) (nonneg h _ _)
  have hd : ‖U o o * x o‖ + A*δ*u o ≤ P o o * (A * u o) := by
    rw [norm_mul]
    have ha := mul_le_mul_of_nonneg_right ho (mul_nonneg hA (hu o).le)
    linarith only [ha, mul_le_mul_of_nonneg_left (hx o) (norm_nonneg (U o o))]
  have hh := one_short o hf hd
  simp_rw [mul_left_comm (P o _) A] at hh
  rw [← Finset.mul_sum,← dotProduct,← Matrix.mulVec,hp] at hh
  exact (add_le_add_left (norm_sum_le _ _) _).trans hh

theorem lost (h : Controls P U) (hp : P *ᵥ u = u) (hx : Dom u A x)
    (hA : 0 ≤ A) (hu : ∀ i, 0 < u i) (ho : ‖U o o‖ + δ ≤ P o o)
    (hδ : 0 ≤ δ) (hm : ∀ i, M * u i ≤ (P^l) i o * u o) :
    Dom u (A * (1-M*δ)) ((U^(l+1)) *ᵥ x) := by
  intro i
  have he := row_loss (control_pow h l) (fix_pow hp l)
    (stable h hp hx) (at_site h hp hx hA hu ho) i
  rw [pow_succ,← mulVec_mulVec]
  linarith only [he,mul_le_mul_of_nonneg_left (hm i) (mul_nonneg hA hδ)]

end
end Theory.KitaevCut.PairDecay
