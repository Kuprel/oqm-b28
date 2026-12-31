import SlideRange

/-!
# Tests involving one scalar at the center or two insertion positions
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Slide
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix Walsh
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem single_of_middle (hz : 0 < z)
    (test : ∀ᶠ i in atTop, ∀ (t r : ℝ) (u : Vec (i+i)) (v : Vec (i+i+1)),
      0 < t → t < r → r ≤ 1 →
      t ∈ Ioo (firstRoot (i+i)) (lastRoot (i+i)) →
      r ∈ Ioo (firstRoot (i+i+1)) (lastRoot (i+i+1)) →
      Good (D t (i+i)) u 0 → Good (D r (i+i+1)) v 0 →
      u ⬝ᵥ (direction (i+i) *ᵥ u) ≤ 0 → v ⬝ᵥ (direction (i+i+1) *ᵥ v) ≤ 0 →
      z*r ≤ |mass i u v - (Real.sqrt 2 - 1 - r/2)|) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra h
  obtain ⟨i,hi,he⟩ := ((regular_even hp hz h).and_eventually test).exists
  obtain ⟨t,r,u,v,ht,htr,hr,lt,lr,hu,hv,du,dv,hs⟩ := hi
  exact (not_le.mpr (center_uniform rfl ht (ht.trans htr) hu hv hs))
    (he t r u v ht htr hr lt lr hu hv du dv)

theorem single_of_spread (hz : 0 < z)
    (test : ∀ᶠ n in atTop, ∀ (t r : ℝ) (u : Vec n) (v : Vec (n+1)),
      0 < t → t < r → r ≤ 1 → Good (D t n) u 0 → Good (D r (n+1)) v 0 →
      ∃ i ≤ n, ∃ j ≤ n, z*r ≤ (rel i u v - mass i u v) - (rel j u v - mass j u v)) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra h
  have h₀ : 0 < z/2 := by positivity
  have f : ∃ᶠ n in atTop, regular n (z/2) := by
    by_contra hf
    exact large_of_cofinal _ (not_frequently.mp hf) (regular_outside hp h₀ h)
  obtain ⟨n,hn,he⟩ := (f.and_eventually test).exists
  obtain ⟨t,r,u,v,ht,htr,hr,_,_,hu,hv,_,_,hs⟩ := hn
  obtain ⟨i,hi,j,hj,hh⟩ := he _ _ _ _ ht htr hr hu hv
  linarith only [(abs_lt.mp (hs i hi)).2,(abs_lt.mp (hs j hj)).1,hh]

end
end Theory.KitaevCut.Slide
