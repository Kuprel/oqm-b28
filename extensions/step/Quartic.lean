import Kitaev.Cut.Cubic

/-!
A fourth-order criterion for the signed ground energy.
At a kernel vector (x,y) of the interpolating charge, both block equations
determine the mixed product of x and T y. The anticommutator then controls
the entire mass of the lower block.
-/
set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Set
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : ℝ} {D T J : Matrix ι ι ℝ}

private theorem obstruction_quartic {κ t X Y L : ℝ} (he : 0 < e) (hk : 0 < κ) (hL : 0 < L)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 < X) (hy : 0 ≤ Y)
    (a : κ * X ≤ (t*e)^2 * Y)
    (b : L * Y ≤ (t*e)^2 * X)
    (c : κ * (t^2*X + Y) ≤ ((1-t^2)*e)^2 * Y) :
    κ * L ≤ e^4/4 := by
  have hp : 0 < t^2 := by
    by_contra! hn
    have : t = 0 := by nlinarith
    subst t
    simp at a
    exact (mul_pos hk hx).not_ge a
  have h : κ * L ≤ (t^2)^2 * e^4 := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ L by positivity),
      mul_le_mul_of_nonneg_left b (sq_nonneg (t*e))]
  have h' : κ * L ≤ (1-t^2)^2 * e^4 := by
    apply le_of_mul_le_mul_right _ (mul_pos hp hx)
    linarith only [mul_le_mul_of_nonneg_left c (show 0 ≤ L by positivity),
      mul_le_mul_of_nonneg_left b (sq_nonneg ((1-t^2)*e)),
      show 0 ≤ κ*L*Y by positivity]
  rcases le_total (t^2) (1/2) with hl | hl
  · have hh : (t^2)^2 ≤ 1/4 := by nlinarith
    linarith only [h, mul_le_mul_of_nonneg_right hh (show 0 ≤ e^4 by positivity)]
  · have hh : (1-t^2)^2 ≤ 1/4 := by
      have : t^2 ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith
    linarith only [h', mul_le_mul_of_nonneg_right hh (show 0 ≤ e^4 by positivity)]

theorem crossing_quartic (h : Site e D T J) (he : 0 < e) {κ : ℝ} (hk : 0 < κ)
    (hL : 0 < 2*(1+e)-e^2)
    (low0 : ∀ v, κ * (v ⬝ᵥ v) ≤ q D v) (low1 : ∀ v, κ * (v ⬝ᵥ v) ≤ q (P e 1 D T) v)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {v : ι ⊕ ι → ℝ} (hv : v ⬝ᵥ v = 1)
    (hz : P e t D T *ᵥ v = 0) : κ * (2*(1+e)-e^2) ≤ e^4/4 := by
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
  have sy : D *ᵥ y + (2:ℝ) • (T *ᵥ y) = (t*e) • x := by
    rw [sub_mulVec, neg_mulVec, smul_mulVec] at s
    rw [eq_neg_of_add_eq_zero_left s]
    module
  have mixed : 2 * (x ⬝ᵥ (T *ᵥ y)) = t*e * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    have m := congrArg (fun z => x ⬝ᵥ z) sy
    simp only [dotProduct_add, symm_dot h.dsym x y, r, neg_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at m
    linarith only [m]
  have b : (2*(1+e)-e^2)*(y ⬝ᵥ y) ≤ (t*e)^2 * (x ⬝ᵥ x) := by
    have c := congrArg (fun A => y ⬝ᵥ (A *ᵥ y)) h.anti
    simp only [add_mulVec, ← mulVec_mulVec, smul_mulVec, sub_mulVec, one_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at c
    rw [symm_dot h.dsym y (T *ᵥ y), symm_dot h.tsym y (D *ᵥ y), dotProduct_comm (D *ᵥ y)] at c
    have m := congrArg (fun z => (T *ᵥ y) ⬝ᵥ z) sy
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, unit_image h.tsym h.tsq] at m
    rw [dotProduct_comm _ x] at m
    have u : (t*e)^2 ≤ e^2 :=
      pow_le_pow_left₀ (mul_nonneg ht.1 he.le) (mul_le_of_le_one_left he.le ht.2) 2
    linarith only [c, m, h.jle y, congrArg (fun a : ℝ => t*e*a) mixed,
      mul_le_mul_of_nonneg_right u (dot_self_nonneg y)]
  have hx : 0 < x ⬝ᵥ x := by
    rcases (dot_self_nonneg x).eq_or_lt with h0 | hp
    · rw [← h0, mul_zero] at b
      have hy := nonpos_of_mul_nonpos_right b hL
      rw [dot_sum] at hv
      change x ⬝ᵥ x + y ⬝ᵥ y = 1 at hv
      linarith
    · exact hp
  refine obstruction_quartic he hk hL ht hx (dot_self_nonneg y) ?_ b ?_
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

theorem step_sign_quartic [Nonempty ι] (h : Site e D T J) (he : 0 < e) {κ : ℝ} (hk : 0 < κ)
    (hκ : e^4/4 < κ*(2*(1+e)-e^2))
    (low0 : ∀ v, κ * (v ⬝ᵥ v) ≤ q D v) (low1 : ∀ v, κ * (v ⬝ᵥ v) ≤ q (P e 1 D T) v)
    (h0 : ∃ u s, Good D u s ∧ s < 0) : ∃ u s, Good (P e 1 D T) u s ∧ s < 0 := by
  have hL : 0 < 2*(1+e)-e^2 := pos_of_mul_pos_right (lt_trans (by positivity) hκ) hk.le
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
    exact hκ.not_ge (crossing_quartic h he hk hL low0 low1 ht hab.unit (by rw [hab.eig, zero_smul]))

end
end Theory.KitaevCut

set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Set UnsolvedTargets UnsolvedTargets.Kitaev ManyBitPauli KitaevLimit KitaevBlock KitaevBound
open scoped ComplexOrder
noncomputable section
variable {e α : ℝ}

theorem ground_sign_quartic (he : 0 < e) (h1 : e < 1) {κ : ℝ} (hκ : e^4/4 < κ*(2*(1+e)-e^2))
    (low : ∀ n v, κ * (v ⬝ᵥ v) ≤ q (D e n) v) : ∀ n, ∃ u s, Good (D e n) u s ∧ s < 0
  | 0 => by
    refine ⟨fun _ => 1, e-1, ⟨fun _ => zero_le_one, ?_, ?_, fun v => ?_⟩, by linarith⟩
    · show ∑ _x : Unit, (1:ℝ)*1 = 1; simp
    · simp [D, smul_mulVec]
    · rw [q, D, smul_mulVec, one_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      exact le_of_eq (by ring)
  | n+1 => by
    have hL : 0 < 2*(1+e)-e^2 := by nlinarith
    have hk : 0 < κ := pos_of_mul_pos_left (lt_trans (by positivity) hκ) hL.le
    exact step_sign_quartic (site he n) he hk hκ (low n) (low (n+1)) (ground_sign_quartic he h1 hκ low n)

theorem small_vector_quartic (he : 0 < e) (h1 : e < 1) {κ : ℝ} (hκ : e^4/4 < κ*(2*(1+e)-e^2))
    (low : ∀ n v, κ * (v ⬝ᵥ v) ≤ q (D e n) v) (n : ℕ) :
    ∃ u : Cube n → ℝ, u ⬝ᵥ u = 1 ∧ q (D e n) u ≤ 1 := by
  obtain ⟨u, s, h, hs⟩ := ground_sign_quartic he h1 hκ low n
  have := ground_ge he h
  refine ⟨u, h.unit, ?_⟩
  rw [q, h.eig, dotProduct_smul, smul_dotProduct, h.unit, smul_eq_mul, smul_eq_mul]
  nlinarith

/-- A uniform lower bound above the fourth-order threshold implies restoration. -/
theorem density_zero_quartic (ha : 1/3 < α) (hb : α < 1/2) {κ : ℝ}
    (hκ : ((1-2*α)/α)^4/4 < κ*(2*(1+(1-2*α)/α)-((1-2*α)/α)^2))
    (low : ∀ n (v : Cube n → ℝ), κ * (v ⬝ᵥ v) ≤ q (D ((1-2*α)/α) n) v) : densityE α = 0 := by
  have h0 : 0 < α := by linarith
  exact density_zero_of_trials ha hb (small_vector_quartic (div_pos (by linarith) h0)
    ((div_lt_one h0).mpr (by linarith)) hκ low)

end
end Theory.KitaevCut
