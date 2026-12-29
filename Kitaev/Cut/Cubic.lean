import Kitaev.Cut.Length
import Kitaev.Cut.Crossing
import Kitaev.Cut.Link

/-!
Theorem A with a cubic threshold. The sign induction and trial state
follow Cut/Cube and Cut/Link, with the new crossing estimate at each step.
-/
set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Set UnsolvedTargets UnsolvedTargets.Kitaev ManyBitPauli KitaevLimit KitaevBlock KitaevBound
open scoped ComplexOrder
noncomputable section
variable {e α : ℝ}

theorem ground_sign_cubic (he : 0 < e) (h1 : e < 1) {κ : ℝ} (hκ : e^3/16 ≤ κ)
    (low : ∀ n v, κ * (v ⬝ᵥ v) ≤ q (D e n) v) : ∀ n, ∃ u s, Good (D e n) u s ∧ s < 0
  | 0 => by
    refine ⟨fun _ => 1, e-1, ⟨fun _ => zero_le_one, ?_, ?_, fun v => ?_⟩, by linarith⟩
    · show ∑ _x : Unit, (1:ℝ)*1 = 1; simp
    · simp [D, smul_mulVec]
    · rw [q, D, smul_mulVec, one_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      exact le_of_eq (by ring)
  | n+1 => by
    have hk : 0 < κ := lt_of_lt_of_le (by positivity) hκ
    have hcross : e^4/4 < κ*(κ+4*e) := by
      linarith only [sq_pos_of_pos hk, mul_le_mul_of_nonneg_right hκ he.le]
    exact step_sign_cubic (site he n) he hk hcross (low n) (low (n+1)) (ground_sign_cubic he h1 hκ low n)

theorem small_vector_cubic (he : 0 < e) (h1 : e < 1) {κ : ℝ} (hκ : e^3/16 ≤ κ)
    (low : ∀ n v, κ * (v ⬝ᵥ v) ≤ q (D e n) v) (n : ℕ) :
    ∃ u : Cube n → ℝ, u ⬝ᵥ u = 1 ∧ q (D e n) u ≤ 1 := by
  obtain ⟨u, s, h, hs⟩ := ground_sign_cubic he h1 hκ low n
  have := ground_ge he h
  refine ⟨u, h.unit, ?_⟩
  rw [q, h.eig, dotProduct_smul, smul_dotProduct, h.unit, smul_eq_mul, smul_eq_mul]
  nlinarith

/-- A unit trial vector at every length suffices. -/
theorem density_zero_of_trials (ha : 1/3 < α) (hb : α < 1/2)
    (trials : ∀ n, ∃ u : Cube n → ℝ, u ⬝ᵥ u = 1 ∧ q (D ((1-2*α)/α) n) u ≤ 1) :
    densityE α = 0 := by
  have h0 : 0 < α := by linarith
  have he : 0 < (1-2*α)/α := div_pos (by linarith) h0
  have hr : 1-α = α*(1+(1-2*α)/α) := by field_simp; ring
  rw [zero_iff_bounded ⟨h0.le, hb.le⟩]
  rintro (_ | n)
  · rw [line_zero]; norm_num
  obtain ⟨u, hu, hq⟩ := trials n
  let ψ := cast n u
  have hψ : nsq ψ = 2 := by rw [nsq_cast, hu, mul_one]
  have hA : (A ((1-2*α)/α) n *ᵥ u) ⬝ᵥ (A ((1-2*α)/α) n *ᵥ u) ≤ 9 := by
    rw [A, add_mulVec, add_mulVec]
    refine (dot_add3 _ _ _).trans ?_
    rw [unit_image (site he n).tsym (site he n).tsq, unit_image (L_symm n) (L_sq n), hu]
    have : (D ((1-2*α)/α) n *ᵥ u) ⬝ᵥ (D ((1-2*α)/α) n *ᵥ u) ≤ 1 := hq
    linarith
  have hB : nsq (block n α *ᵥ ψ) ≤ 9/2 := by
    rw [block_link hr, nsq_smul, nsq_cast, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, pow_two (sgn n), sgn_sq, one_mul]
    nlinarith [dot_self_nonneg (A ((1-2*α)/α) n *ᵥ u)]
  have hL : nsq ((1-α) • (b (Fin.last n) *ᵥ ψ)) ≤ 2 := by
    have e1 : nsq (b (Fin.last n) *ᵥ ψ) = nsq ψ := by
      have := nsq_mulVec (b_herm (Fin.last n)) ψ
      rw [b_sq, one_mulVec, nsq_star] at this
      exact_mod_cast this.symm
    have e2 : ((1-α) • (b (Fin.last n) *ᵥ ψ)) = ((1-α : ℝ) : ℂ) • (b (Fin.last n) *ᵥ ψ) := by
      rw [Complex.coe_smul]
    rw [e2, nsq_smul, e1, hψ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hQ : nsq (lineQ (n+1) α *ᵥ ψ) ≤ 13 := by
    have e : lineQ (n+1) α = block n α - (1-α) • b (Fin.last n) := by rw [block, add_sub_cancel_right]
    rw [e, sub_mulVec, smul_mulVec]
    exact (nsq_sub _ _).trans (by linarith)
  obtain ⟨hp, -⟩ := line_bottom α (n+1)
  have key := hp.dotProduct_mulVec_nonneg ψ
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, nsq_star, energy, smul_mulVec,
    dotProduct_smul, nsq_mulVec (line_herm α), hψ, smul_eq_mul, smul_eq_mul] at key
  have key' : (0:ℝ) ≤ 1/2 * nsq (lineQ (n+1) α *ᵥ ψ) - lineE α (n+1) * 2 := by
    have := (Complex.le_def.mp key).1
    simpa using this
  linarith

/-- A uniform lower bound of ε³/16 on every signed square implies restoration. -/
theorem density_zero_cubic (ha : 1/3 < α) (hb : α < 1/2) {κ : ℝ} (hκ : ((1-2*α)/α)^3/16 ≤ κ)
    (low : ∀ n (v : Cube n → ℝ), κ * (v ⬝ᵥ v) ≤ q (D ((1-2*α)/α) n) v) : densityE α = 0 := by
  have h0 : 0 < α := by linarith
  exact density_zero_of_trials ha hb (small_vector_cubic (div_pos (by linarith) h0)
    ((div_lt_one h0).mpr (by linarith)) hκ low)

/-- A concrete sufficient bound strictly below the B28 target coupling. -/
theorem target_4699 (low : ∀ n (v : Cube n → ℝ),
    1/7500 * (v ⬝ᵥ v) ≤ q (D (602/4699) n) v) : densityE (4699/10000) = 0 := by
  apply density_zero_cubic (κ := 1/7500) (by norm_num) (by norm_num) (by norm_num)
  rw [show ((1-2*(4699/10000:ℝ))/(4699/10000)) = 602/4699 by norm_num]
  exact low

/-- It suffices to know the sign along any unbounded sequence of lengths. -/
theorem density_zero_of_cofinal_sign (ha : 1/3 < α) (hb : α < 1/2)
    {s : ℕ → ℝ} (hs : ∀ n, ∃ u, Good (D ((1-2*α)/α) n) u (s n))
    (cofinal : ∀ n, ∃ m ≥ n, s m ≤ 0) : densityE α = 0 := by
  have he : 0 < (1-2*α)/α := div_pos (by linarith) (by linarith)
  apply density_zero_of_trials ha hb
  intro n
  obtain ⟨m, hnm, hm⟩ := cofinal n
  obtain ⟨u, hu⟩ := hs n
  have hn := ((signed_strictMono he hs).monotone hnm).trans hm
  have hl := ground_ge he hu
  refine ⟨u, hu.unit, ?_⟩
  rw [q, hu.eig, dotProduct_smul, smul_dotProduct, hu.unit, smul_eq_mul, smul_eq_mul]
  nlinarith

end
end Theory.KitaevCut

