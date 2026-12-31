import WalshBudget

/-!
# The overlap matrix forced at almost all sizes in Turn.harmonic weight
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Walsh
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def AlmostDiagonal (r : ℝ) (u : Vec n) (v : Vec (n+1)) (z : ℝ) :=
  boundary u v < z * reference u v ∧
    |2*doubleFlip u v - r*reference u v| < z * reference u v

def Pattern (n : ℕ) (z : ℝ) :=
  ∃ (t r : ℝ) (u : Vec n) (v : Vec (n+1)), 0 < t ∧ t < r ∧ r ≤ 1 ∧
    t ∈ Ioo (firstRoot n) (lastRoot n) ∧ r ∈ Ioo (firstRoot (n+1)) (lastRoot (n+1)) ∧
    Good (D t n) u 0 ∧ Good (D r (n+1)) v 0 ∧
    u ⬝ᵥ (direction n *ᵥ u) ≤ 0 ∧ v ⬝ᵥ (direction (n+1) *ᵥ v) ≤ 0 ∧
    AlmostDiagonal r u v z

theorem no_pattern (h : ¬ Pattern n z) : Comparison n z := by
  intro t r u v ht htr hr xt xr hu hv du dv
  by_contra! hd
  refine h ⟨t,r,u,v,ht,htr,hr,xt,xr,hu,hv,du,dv,?_,?_⟩
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans_lt hd
  · exact (le_add_of_nonneg_left (boundary_pos ht (ht.trans htr) hu hv).le).trans_lt hd

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem failure (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) (hz : 0 < z) :
    Summable (Turn.harmonic {n | ¬ Pattern n z}) := by
  let S := {n | ¬ Pattern n z}
  let f := S.indicator (fun _ => z)
  have hf (n : ℕ) : 0 ≤ f n := indicator_nonneg (fun _ _ => hz.le) n
  have test (n : ℕ) : Comparison n (f n) := by
    by_cases hn : n ∈ S
    · rw [show f n = z from indicator_of_mem hn _]
      exact no_pattern hn
    rw [show f n = 0 from indicator_of_notMem hn _]
    exact nonneg_comparison le_rfl
  have hs := (budget hp hf test hfail).mul_left (1/z)
  refine hs.congr fun n => ?_
  change 1 / z * (f n / (n+1:ℝ)) = Turn.harmonic S n
  by_cases hn : n ∈ S
  · rw [show f n = z from indicator_of_mem hn _, Turn.harmonic,indicator_of_mem hn]
    field_simp
  rw [show f n = 0 from indicator_of_notMem hn _, Turn.harmonic,indicator_of_notMem hn,zero_div,mul_zero]

theorem single_of_excluding {S : Set ℕ} (hs : ¬ Summable (Turn.harmonic S))
    (hz : 0 < z) (test : ∀ n ∈ S, ¬ Pattern n z) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra h
  refine hs (Summable.of_nonneg_of_le (harmonic_nonneg S) ?_ (failure hp h hz))
  intro n
  by_cases hn : n ∈ S
  · simp only [Turn.harmonic,indicator_of_mem hn,
      indicator_of_mem (show n ∈ {n | ¬ Pattern n z} from test n hn),le_refl]
  rw [Turn.harmonic,indicator_of_notMem hn]
  exact harmonic_nonneg _ _

theorem frequent (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) (hz : 0 < z) :
    ∃ᶠ n in atTop, Pattern n z := by
  by_contra h
  exact large_of_cofinal _ (not_frequently.mp h) (failure hp hfail hz)

end
end Theory.KitaevCut.Walsh
