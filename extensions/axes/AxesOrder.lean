import Kitaev.Cut.Transitions

/-!
# Strict ordering under a positive rescaling
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.Axes
open Finset Matrix KitaevLimit Set
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

/-- The denominators in degrees up to `m` are positive. Beyond `m`
they vanish and the numerators include a nonzero term. -/
structure Ladder (I : Finset ℕ) (A B : ℕ → ℝ) (m : ℕ) : Prop where
  base : 0 ∈ I
  pos : ∀ i ≤ m, 0 < B i
  tail : ∀ i ∈ I, m < i → B i = 0
  nonneg : ∀ i ∈ I, 0 ≤ A i
  extra : ∃ j ∈ I, m < j ∧ 0 < A j
  adj : ∀ i < m, A i * B (i+1) ≤ A (i+1) * B i

variable {I : Finset ℕ} {A B : ℕ → ℝ}

theorem Ladder.step (h : Ladder I A B m) (hi : i ≤ j) (hj : j ≤ m) :
    A i * B j ≤ A j * B i := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hp := h.pos j (by omega)
    have u := mul_le_mul_of_nonneg_right (ih (by omega)) (h.pos _ hj).le
    have v := mul_le_mul_of_nonneg_right (h.adj j hj) (h.pos i (by omega)).le
    apply le_of_mul_le_mul_right _ hp
    linarith only [u, v]

theorem Ladder.pair (h : Ladder I A B m) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≤ j) :
    A i * B j ≤ A j * B i := by
  by_cases e : j ≤ m
  · exact h.step hij e
  rw [h.tail _ hj (by omega),mul_zero]
  refine mul_nonneg (h.nonneg _ hj) ?_
  by_cases f : i ≤ m
  · exact (h.pos i f).le
  rw [h.tail _ hi (by omega)]

theorem Ladder.up (h : Ladder I A B m) (hz : 1 < z) :
    (∑ i ∈ I, A i) * (∑ i ∈ I, B i * z^i) <
    (∑ i ∈ I, A i * z^i) * (∑ i ∈ I, B i) := by
  let f (i j : ℕ) := (A j * B i - A i * B j) * (z^j - z^i)
  have nn : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ f i j := by
    intro i hi j hj
    rcases le_total i j with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (h.pair hi hj hij))
        (sub_nonneg.mpr (pow_le_pow_right₀ hz.le hij))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h.pair hj hi hji))
      (sub_nonpos.mpr (pow_le_pow_right₀ hz.le hji))
  have e : 0 < ∑ i ∈ I, ∑ j ∈ I, f i j := by
    apply sum_pos' (fun i hi => sum_nonneg (nn i hi))
    refine ⟨0,h.base,sum_pos' (nn 0 h.base) ?_⟩
    obtain ⟨j,hj,u,v⟩ := h.extra
    refine ⟨j,hj,mul_pos (sub_pos.mpr ?_) (sub_pos.mpr (pow_lt_pow_right₀ hz (by omega)))⟩
    rw [h.tail _ hj u, mul_zero]
    exact mul_pos v (h.pos _ (Nat.zero_le _))
  have split (i j : ℕ) : f i j =
      B i * (A j * z^j) - A i * (B j * z^j) +
      (A i * z^i) * B j - (B i * z^i) * A j := by unfold f; ring
  simp only [split,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul] at e
  linarith only [e]

end
end Theory.KitaevCut.Axes
