import LogRatioSquare

/-!
# Uniform comparison for all positive cut ground states
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LogRatio
open Matrix Finset Set
open scoped Topology
noncomputable section

variable {m n i j k : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Cube n → ℝ} {v : Cube (n+1) → ℝ}

theorem balanced (ht : Window z t) (hu : Good (D t n) u s) :
    (chain ht n s).Balanced u := by
  intro x
  change outgoing t n u x = (price t n x - s^2/2) * u x
  have h := square_row ht.ht.1 n u x
  rw [← mulVec_mulVec,hu.eig,mulVec_smul,hu.eig,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul] at h
  linarith only [h]

/-- A single pair flip, including the one-bit flip at the right endpoint. -/
theorem one_flip (ht : Window z t) (hu : Good (D t n) u s) (hi : i < n) (x : Cube n) :
    u (edge n i x) ≤ Real.exp (35*z) * u x := by
  have g := site ht.ht.1 n
  exact (chain ht n s).harnack u (hu.pos g.neg g.conn) (balanced ht hu) hi x

theorem first_pair (ht : Window z t) (hu : Good (D t n) u s) (x : Cube n) :
    u (pair n x) ≤ Real.exp (35*z) * u x := by
  rcases eq_zero_or_pos n with hn|hn
  · subst n
    exact le_mul_of_one_le_left (hu.nonneg x) (Real.one_le_exp_iff.mpr (by linarith [ht.hz]))
  · rw [← edge_zero]; exact one_flip ht hu hn x

theorem left_right (ht : Window z t) (hv : Good (D t (n+1)) v s) (x : Cube n) :
    left v (headFlip n x) ≤ Real.exp (35*z) * right v x ∧
    right v (headFlip n x) ≤ Real.exp (35*z) * left v x :=
  ⟨first_pair ht hv (Sum.inr x), first_pair ht hv (Sum.inl x)⟩

theorem first_pair_overlap (ht : Window z t) (hu : Good (D t n) u s) :
    Real.exp (-(35*z)) ≤ u ⬝ᵥ (J n *ᵥ u) := by
  have h (x : Cube n) : Real.exp (-(35*z)) * (u x * u x) ≤ u x * (J n *ᵥ u) x := by
    have g := first_pair ht hu (pair n x)
    rw [pair_twice] at g
    rw [act_J,Real.exp_neg,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (Real.exp_pos _)).mpr g) (hu.nonneg x)
  have zz := sum_le_sum (s := univ) fun x _ => h x
  rw [← mul_sum] at zz
  change Real.exp (-(35*z)) * (u ⬝ᵥ u) ≤ _ at zz
  rwa [hu.unit,mul_one] at zz

theorem one_flip_large (ht : t ∈ Set.Icc (1/8) 1) (hu : Good (D t n) u s) (hi : i < n)
    (x : Cube n) : u (edge n i x) ≤ Real.exp 35 * u x := by
  simpa only [mul_one] using one_flip (window_large ht) hu hi x

theorem one_flip_uniform (hc : 0 < c) (hct : c ≤ t) (ht : t ≤ 1)
    (hu : Good (D t n) u s) (hi : i < n) (x : Cube n) :
    u (edge n i x) ≤ Real.exp (35*(1-Real.log c / 3)) * u x :=
  one_flip (window hc hct ht) hu hi x

end
end Theory.KitaevCut.LogRatio
