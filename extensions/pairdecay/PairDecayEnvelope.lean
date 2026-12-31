import CrowdingReturn

/-!
# Entrywise estimates along a positive eigenvector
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

def Controls (P : Matrix ι ι ℝ) (U : Matrix ι ι ℂ) := ∀ i j, ‖U i j‖ ≤ P i j

def Dom (u : ι → ℝ) (A : ℝ) (x : ι → ℂ) := ∀ i, ‖x i‖ ≤ A * u i

omit [Fintype ι] [DecidableEq ι] in
theorem nonneg (h : Controls P U) (i j : ι) : 0 ≤ P i j :=
  (norm_nonneg _).trans (h i j)

omit [DecidableEq ι] in
theorem control_mul {Q : Matrix ι ι ℝ} (h : Controls P U) (g : Controls Q V) :
    Controls (P * Q) (U * V) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (h i m) (g m j) (norm_nonneg _) (nonneg h _ _)

theorem control_pow (h : Controls P U) (k : ℕ) : Controls (P^k) (U^k) := by
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero,Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact control_mul ih h

theorem fix_pow (hp : P *ᵥ u = u) (k : ℕ) : (P^k) *ᵥ u = u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,← mulVec_mulVec,hp,ih]

omit [DecidableEq ι] in
theorem base_bound (h : Controls P U) (hx : Dom u A x) (i : ι) :
    ‖(U *ᵥ x) i‖ ≤ A * (P *ᵥ u) i := by
  simp only [mulVec,dotProduct,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul,mul_left_comm A]
  exact mul_le_mul (h i j) (hx j) (norm_nonneg _) (nonneg h _ _)

omit [DecidableEq ι] in
theorem stable (h : Controls P U) (hp : P *ᵥ u = u) (hx : Dom u A x) :
    Dom u A (U *ᵥ x) := by
  intro i
  exact (base_bound h hx i).trans (by rw [hp])

omit [Fintype ι] [DecidableEq ι] in
theorem dom_add (hx : Dom u A x) (hy : Dom u B y) : Dom u (A+B) (x+y) := by
  intro i
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hx i) (hy i))

omit [Fintype ι] [DecidableEq ι] in
theorem dom_mono (hu : ∀ i, 0 < u i) (hx : Dom u A x) (h : A ≤ B) : Dom u B x :=
  fun i => (hx i).trans (mul_le_mul_of_nonneg_right h (hu i).le)

omit [DecidableEq ι] in
theorem bounded (hu : ∀ i, 0 < u i) (x : ι → ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ i, x i ≤ A * u i := by
  obtain ⟨A,hA⟩ := (Set.finite_range (fun i => x i / u i)).bddAbove
  exact ⟨max A 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun i =>
    (div_le_iff₀ (hu i)).mp ((hA (Set.mem_range_self i)).trans (le_max_left _ _))⟩

end
end Theory.KitaevCut.PairDecay
