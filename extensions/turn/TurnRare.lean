import TurnVariation

/-!
# The failure pattern outside a set of finite harmonic sum
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Turn
open Matrix Filter Set KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q₀ K x y z ε α β : ℝ}

/-- The three bounds in the conclusion are strict. -/
def severe (n : ℕ) (K t r : ℝ) (u : Cube n → ℝ) (v : Cube (n+1) → ℝ) : Prop :=
  K*((n:ℝ)+1)*(r-t) < r ∧
  K*((n:ℝ)+1) * (u ⬝ᵥ added v) < -((direction n *ᵥ u) ⬝ᵥ kept v) ∧
  K*weight n * boundary u v < 1

theorem small_implies_severe {u : Cube n → ℝ} {v : Cube (n+1) → ℝ}
    (ht : 0 < t) (htr : t < r) (hK : 0 ≤ K) (hu : Good (D t n) u 0)
    (hv : Good (D r (n+1)) v 0)
    (hs : K * ((r-t)/r + boundary u v / weight n) < 1 / ((n:ℝ)+1)) :
    severe n K t r u v := by
  have hr := ht.trans htr
  have hδ := sub_pos.mpr htr
  have hy := div_pos hδ hr
  have hb := div_pos (boundary_pos ht hr hu hv) (weight_pos n)
  rw [lt_div_iff₀ (by positivity),mul_add K,add_mul] at hs
  obtain ⟨a,b⟩ := And.intro
    (show K*((r-t)/r)*((n:ℝ)+1) < 1 by
      linarith only [hs,mul_nonneg (mul_nonneg hK hb.le) (show 0 ≤ (n:ℝ)+1 by positivity)])
    (show K*(boundary u v / weight n)*((n:ℝ)+1) < 1 by
      linarith only [hs,mul_nonneg (mul_nonneg hK hy.le) (show 0 ≤ (n:ℝ)+1 by positivity)])
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ hr] at a
  have l : K*((n:ℝ)+1)*(r-t) < r := by linarith only [a]
  refine ⟨l,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hδ.le
    linarith only [gap_pair ht hu hv,mul_lt_mul_of_pos_right l (added_pos ht hr hu hv)]
  · rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ (weight_pos _),← weight_sq] at b
    apply lt_of_mul_lt_mul_right _ (weight_pos n).le
    linarith only [b]

variable {z₀ : ℕ → ℝ} {u : ∀ j, Cube (N+j) → ℝ}

def cost (N : ℕ) (z₀ : ℕ → ℝ) (u : ∀ j, Cube (N+j) → ℝ) (j : ℕ) : ℝ :=
  (z₀ (j+1)-z₀ j) / z₀ (j+1) + boundary (u j) (u (j+1)) / weight (N+j)

theorem Chain.cost_pos (h : Chain N b z₀) (hu : ∀ j, Good (D (z₀ j) (N+j)) (u j) 0) (j : ℕ) :
    0 < cost N z₀ u j := by
  have hr := (h.root (j+1)).1
  exact add_pos (div_pos (sub_pos.mpr (h.grows j.lt_succ_self)) hr)
    (div_pos (boundary_pos (h.root j).1 hr (hu j) (hu (j+1))) (weight_pos _))

theorem Chain.summable_cost (h : Chain N b z₀) (hu : ∀ j, Good (D (z₀ j) (N+j)) (u j) 0) :
    Summable (cost N z₀ u) := h.relative.add (h.summable_boundary hu)

def harmonic (S : Set ℕ) (n : ℕ) : ℝ := S.indicator (fun j => 1 / ((j:ℝ)+1)) n

theorem harmonic_nonneg (S : Set ℕ) (n : ℕ) : 0 ≤ harmonic S n := by
  by_cases h : n ∈ S
  · rw [harmonic,indicator_of_mem h]
    positivity
  · rw [harmonic,indicator_of_notMem h]

theorem Chain.exceptional (h : Chain N b z₀) (hu : ∀ j, Good (D (z₀ j) (N+j)) (u j) 0)
    (hK : 0 ≤ K) {S : Set ℕ}
    (hS : ∀ j, N+j ∈ S → ¬ severe (N+j) K (z₀ j) (z₀ (j+1)) (u j) (u (j+1))) :
    Summable (harmonic S) := by
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun j => harmonic_nonneg _ _) ?_
    ((h.summable_cost hu).mul_left K)
  intro j
  rw [Nat.add_comm j N]
  by_cases hj : N+j ∈ S
  · rw [harmonic,indicator_of_mem hj]
    exact le_of_not_gt fun hs => hS j hj
      (small_implies_severe (h.root j).1 (h.grows j.lt_succ_self) hK (hu j) (hu (j+1)) hs)
  · rw [harmonic,indicator_of_notMem hj]
    exact mul_nonneg hK (h.cost_pos hu j).le

end
end Theory.KitaevCut.Turn
