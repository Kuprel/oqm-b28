import SlideUniform

/-!
# A simultaneous necessary condition at all sites
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Slide
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix Walsh
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def regular (n : ℕ) (z : ℝ) :=
  ∃ (t r : ℝ) (u : Vec n) (v : Vec (n+1)),
    0 < t ∧ t < r ∧ r ≤ 1 ∧
    t ∈ Ioo (firstRoot n) (lastRoot n) ∧ r ∈ Ioo (firstRoot (n+1)) (lastRoot (n+1)) ∧
    Good (D t n) u 0 ∧ Good (D r (n+1)) v 0 ∧
    u ⬝ᵥ (direction n *ᵥ u) ≤ 0 ∧ v ⬝ᵥ (direction (n+1) *ᵥ v) ≤ 0 ∧
    uniform r u v z

theorem necessary (hz : 0 < z) (h : Turn.Pattern n (1/(2*z))) : regular n z := by
  obtain ⟨t,r,u,v,ht,htr,hr,lt,lr,hu,hv,du,dv,hs⟩ := h
  exact ⟨t,r,u,v,ht,htr,hr,lt,lr,hu,hv,du,dv,severe_uniform hz ht htr hu hv hs⟩

theorem even_frequent {S : Set ℕ} (hs : Summable (Turn.harmonic S)) :
    ∃ᶠ i in atTop, i+i ∉ S := by
  by_contra h
  obtain ⟨I,hI⟩ := eventually_atTop.mp (not_frequently.mp h)
  have e : Function.Injective (fun j : ℕ => j+j) := by
    intro a b he
    simp at he
    omega
  have g := (summable_nat_add_iff I).mpr ((hs.comp_injective e).mul_left 2)
  refine not_summable_shift I (Summable.of_nonneg_of_le (fun _ => by positivity) ?_ g)
  intro j
  change _ ≤ 2 * Turn.harmonic S ((j+I)+(j+I))
  rw [Turn.harmonic,indicator_of_mem (not_not.mp (hI (j+I) (by omega)))]
  simp only [Nat.cast_add]
  field_simp
  linarith

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem regular_outside (hz : 0 < z)
    (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    Summable (Turn.harmonic {n | ¬ regular n z}) := by
  have h := return_patterns hp hfail (show 0 ≤ 1/(2*z) by positivity)
  refine Summable.of_nonneg_of_le (harmonic_nonneg _) ?_ h
  intro n
  by_cases hn : regular n z
  · rw [Turn.harmonic,indicator_of_notMem (show n ∉ {m | ¬ regular m z} from not_not.mpr hn)]
    exact harmonic_nonneg _ _
  simp only [Turn.harmonic,indicator_of_mem (show n ∈ {m | ¬ regular m z} from hn),
    indicator_of_mem (show n ∈ {m | ¬ Turn.Pattern m (1/(2*z))} from mt (necessary hz) hn),le_refl]

theorem regular_even (hz : 0 < z)
    (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∃ᶠ i in atTop, regular (i+i) z := by
  simpa only [mem_ofPred_eq,not_not] using even_frequent (regular_outside hp hz hfail)

theorem single_of_site (hz : 0 < z) {S : Set ℕ} (hS : ¬ Summable (Turn.harmonic S))
    (test : ∀ n ∈ S, ¬ regular n z) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 :=
  Turn.single_of_large_set hp hS (show 0 ≤ 1/(2*z) by positivity)
    (fun n hn => mt (necessary hz) (test n hn))

end
end Theory.KitaevCut.Slide
