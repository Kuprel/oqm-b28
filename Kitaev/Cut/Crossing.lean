import Kitaev.Cut.Site

/-!
A zero along the one-site interpolation forces one of its two endpoint
squares to have a small Rayleigh quotient. Test the second endpoint on
(t x, y) so that the entire lower row cancels.
-/
set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Set
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : ℝ} {D T J : Matrix ι ι ℝ}

private theorem obstruction {κ t X Y : ℝ} (he : 0 < e) (hk : 0 < κ)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 < X) (hy : 0 ≤ Y)
    (a : κ * X ≤ (t*e)^2 * Y)
    (b : (κ + 4*e) * Y ≤ (t*e)^2 * X)
    (c : κ * (t^2*X + Y) ≤ ((1-t^2)*e)^2 * Y) :
    κ * (κ + 4*e) ≤ e^4/4 := by
  have hp : 0 < t^2 := by
    by_contra! hn
    have : t = 0 := by nlinarith
    subst t
    simp at a
    exact (mul_pos hk hx).not_ge a
  have h : κ * (κ + 4*e) ≤ (t^2)^2 * e^4 := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ κ+4*e by positivity),
      mul_le_mul_of_nonneg_left b (sq_nonneg (t*e))]
  have h' : κ * (κ + 4*e) ≤ (1-t^2)^2 * e^4 := by
    apply le_of_mul_le_mul_right _ (mul_pos hp hx)
    linarith only [mul_le_mul_of_nonneg_left c (show 0 ≤ κ+4*e by positivity),
      mul_le_mul_of_nonneg_left b (sq_nonneg ((1-t^2)*e)),
      show 0 ≤ κ*(κ+4*e)*Y by positivity]
  rcases le_total (t^2) (1/2) with hl | hl
  · have hh : (t^2)^2 ≤ 1/4 := by nlinarith
    linarith only [h, mul_le_mul_of_nonneg_right hh (show 0 ≤ e^4 by positivity)]
  · have hh : (1-t^2)^2 ≤ 1/4 := by
      have : t^2 ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith
    linarith only [h', mul_le_mul_of_nonneg_right hh (show 0 ≤ e^4 by positivity)]

theorem crossing_bound (h : Site e D T J) (he : 0 < e) {κ : ℝ} (hk : 0 < κ)
    (low0 : ∀ v, κ * (v ⬝ᵥ v) ≤ q D v) (low1 : ∀ v, κ * (v ⬝ᵥ v) ≤ q (P e 1 D T) v)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {v : ι ⊕ ι → ℝ} (hv : v ⬝ᵥ v = 1)
    (hz : P e t D T *ᵥ v = 0) : κ * (κ + 4*e) ≤ e^4/4 := by
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  rw [P, fromBlocks_mulVec] at hz
  have r : D *ᵥ x = -((t*e) • y) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Sum.elim_comp_inl, smul_mulVec, one_mulVec, x, y, Pi.zero_comp]
      using congrArg (fun w => w ∘ Sum.inl) hz
  have s : (t*e) • x + (-D - (2:ℝ) • T) *ᵥ y = 0 := by
    simpa only [Sum.elim_comp_inr, smul_mulVec, one_mulVec, x, y, Pi.zero_comp]
      using congrArg (fun w => w ∘ Sum.inr) hz
  have test (z : ℝ) : P e z D T *ᵥ Sum.elim (0 : ι → ℝ) y =
      Sum.elim ((z*e) • y) (-((t*e) • x)) := by
    have sy := eq_neg_of_add_eq_zero_right s
    simp [P, fromBlocks_mulVec, smul_mulVec, sy]
  have b : (κ+4*e)*(y ⬝ᵥ y) ≤ (t*e)^2 * (x ⬝ᵥ x) := by
    have m := q_start h (Sum.elim (0 : ι → ℝ) y)
    conv_rhs at m => rw [q, test, dot_sum]
    simp [smul_dotProduct, dotProduct_smul, show q D 0 = 0 by simp [q]] at m
    linarith only [m, low0 y]
  have hx : 0 < x ⬝ᵥ x := by
    rcases (dot_self_nonneg x).eq_or_lt with h0 | hp
    · rw [← h0, mul_zero] at b
      have hy := nonpos_of_mul_nonpos_right b (show 0 < κ+4*e by positivity)
      rw [dot_sum] at hv
      change x ⬝ᵥ x + y ⬝ᵥ y = 1 at hv
      linarith
    · exact hp
  refine obstruction he hk ht hx (dot_self_nonneg y) ?_ b ?_
  · have m := low0 x
    rw [q, r] at m
    simp [smul_dotProduct, dotProduct_smul] at m
    linarith only [m]
  · have ev : P e 1 D T *ᵥ Sum.elim (t • x) y =
        Sum.elim (((1-t^2)*e) • y) (0 : ι → ℝ) := by
      rw [P, fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, smul_mulVec, one_mulVec,
        mulVec_smul, r, one_mul]
      congr 1
      · module
      · rw [smul_smul, s]
    have m := low1 (Sum.elim (t • x) y)
    rw [q, ev, dot_sum, dot_sum] at m
    simp [smul_dotProduct, dotProduct_smul] at m
    linarith only [m]

theorem step_sign_cubic [Nonempty ι] (h : Site e D T J) (he : 0 < e) {κ : ℝ} (hk : 0 < κ) (hκ : e^4/4 < κ*(κ+4*e))
    (low0 : ∀ v, κ * (v ⬝ᵥ v) ≤ q D v) (low1 : ∀ v, κ * (v ⬝ᵥ v) ≤ q (P e 1 D T) v)
    (h0 : ∃ u s, Good D u s ∧ s < 0) : ∃ u s, Good (P e 1 D T) u s ∧ s < 0 := by
  obtain ⟨u, s, hu, hs⟩ := h0
  have hu' : Good (P e 0 D T) (Sum.elim u 0) s := by
    refine ⟨?_, ?_, ?_, fun v => ?_⟩
    · rintro (x | x)
      · exact hu.nonneg x
      · exact le_rfl
    · rw [dot_sum]; simpa using hu.unit
    · rw [P, fromBlocks_mulVec]
      ext (x | x)
      · simp [hu.eig]
      · simp
    · refine le_trans ?_ (q_start h v)
      have a1 := hu.least (v ∘ Sum.inl)
      have a2 := hu.least (v ∘ Sum.inr)
      have a3 := dot_self_nonneg (v ∘ Sum.inr)
      rw [dot_sum]
      nlinarith [mul_nonneg he.le a3]
  refine sign_path (A := fun t => P e t D T) ?_ (fun t ht => ?_) (fun t ht a b c d hab hcd => ?_)
    (fun t ht a b hab => ?_) ⟨_, s, hu', hs⟩
  · unfold P
    exact continuous_const.matrix_fromBlocks (by fun_prop) (by fun_prop) continuous_const
  · rcases eq_or_lt_of_le ht.1 with rfl | hp
    · exact ⟨_, _, hu'⟩
    · exact exists_good (P_symm h t) (P_neg h (mul_pos hp he).le) (P_conn h (mul_pos hp he))
  · rcases eq_or_lt_of_le ht.1 with rfl | hp
    · exact (start_unique h he hu hab).symm.trans (start_unique h he hu hcd)
    · exact eig_unique (P_symm h t) (hab.pos (P_neg h (mul_pos hp he).le) (P_conn h (mul_pos hp he)))
        hcd.nonneg hcd.ne hab.eig hcd.eig
  · rintro rfl
    exact hκ.not_ge (crossing_bound h he hk low0 low1 ht hab.unit (by rw [hab.eig, zero_smul]))

end
end Theory.KitaevCut
