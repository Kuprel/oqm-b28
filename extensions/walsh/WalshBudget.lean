import WalshBalance

/-!
# Summability of the normalized discrepancy for a return to positive density
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Walsh
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def ratio (r : ℝ) (u : Vec n) (v : Vec (n+1)) : ℝ :=
  discrepancy r u v / reference u v

variable {z₀ : ℕ → ℝ} {u : ∀ j, Vec (N+j)}

theorem estimate (h : Chain N b z₀) (hu : ∀ j, Good (D (z₀ j) (N+j)) (u j) 0) (j : ℕ) :
    ratio (z₀ (j+1)) (u j) (u (j+1)) / ((N+j:ℕ)+1:ℝ) ≤
      14/(z₀ 0)^2 * (z₀ (j+1)-z₀ j) := by
  have h0 := (h.root 0).1
  have hj := (h.root j).1
  have hk := (h.root (j+1)).1
  have hd := discrepancy_pos hj hk (hu j) (hu (j+1))
  have hp := reference_pos hj hk (hu j) (hu (j+1))
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le
    (h.grows.monotone (Nat.zero_le (j+1))) 2) hd.le
  have h₂ := h₁.trans (discrepancy_bound hj (h.grows j.lt_succ_self)
    (h.bounded (j+1)) (hu j) (hu (j+1)))
  rw [ratio,div_le_iff₀ (by positivity),div_le_iff₀ hp,
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).trans_le h₂

theorem sum_ratio (h : Chain N b z₀) (hu : ∀ j, Good (D (z₀ j) (N+j)) (u j) 0) :
    Summable (fun j => ratio (z₀ (j+1)) (u j) (u (j+1)) / ((N+j:ℕ)+1:ℝ)) :=
  Summable.of_nonneg_of_le (fun j => div_nonneg (div_nonneg
    (discrepancy_pos (h.root j).1 (h.root (j+1)).1 (hu j) (hu (j+1))).le
    (reference_pos (h.root j).1 (h.root (j+1)).1 (hu j) (hu (j+1))).le) (by positivity))
    (estimate h hu) (h.variation.mul_left _)

def Comparison (n : ℕ) (z : ℝ) : Prop :=
  ∀ (t r : ℝ) (x : Vec n) (y : Vec (n+1)), 0 < t → t < r → r ≤ 1 →
    t ∈ Ioo (firstRoot n) (lastRoot n) → r ∈ Ioo (firstRoot (n+1)) (lastRoot (n+1)) →
    Good (D t n) x 0 → Good (D r (n+1)) y 0 →
    x ⬝ᵥ (direction n *ᵥ x) ≤ 0 → y ⬝ᵥ (direction (n+1) *ᵥ y) ≤ 0 →
    z * reference x y ≤ discrepancy r x y

theorem nonneg_comparison (hz : z ≤ 0) : Comparison n z := by
  intro t r x y ht htr _ _ _ hx hy _ _
  exact (mul_nonpos_of_nonpos_of_nonneg hz
    (reference_pos ht (ht.trans htr) hx hy).le).trans
      (discrepancy_pos ht (ht.trans htr) hx hy).le

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem budget {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (test : ∀ n, Comparison n (f n)) (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    Summable (fun n => f n / (n+1:ℝ)) := by
  obtain ⟨k,w,h⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  obtain ⟨v,hv⟩ := h.unit_vectors
  apply (summable_nat_add_iff k).mp
  refine Summable.of_nonneg_of_le (fun j => div_nonneg (hf _) (by positivity)) ?_
    (sum_ratio h (fun j => (hv j).1))
  intro j
  rw [Nat.add_comm j k]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (le_div_iff₀ (reference_pos (h.root j).1 (h.root (j+1)).1
    (hv j).1 (hv (j+1)).1)).mpr
  exact test _ _ _ _ _ (h.root j).1 (h.grows j.lt_succ_self) (h.bounded (j+1))
    (h.inside j) (h.inside (j+1)) (hv j).1 (hv (j+1)).1 (hv j).2 (hv (j+1)).2

theorem single_of_comparison {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hs : ¬ Summable (fun n => f n / (n+1:ℝ))) (test : ∀ n, Comparison n (f n)) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra h
  exact hs (budget hp hf test h)

end
end Theory.KitaevCut.Walsh
