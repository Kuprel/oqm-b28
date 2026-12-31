import LinearCountRange

/-!
# A sublinear number of exceptional coefficients suffices for a single transition
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LinearCount
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory

variable {x y w d g M : ℝ} {l : ℕ}

open scoped Classical
open Cluster

theorem integer (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (m : ℕ) :
    ∀ᶠ n in atTop, ∃ B : ℕ, ∀ᶠ k in atTop,
      k ≤ B * count n k m := by
  obtain ⟨r,_,ha,hb,h⟩ := LinearCount.necessary hp fail
  simpa only [count_eq] using h _ _ ha hb m

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (m : ℕ) (test : ∃ᶠ n in atTop, ∀ B : ℕ, ∃ᶠ k in atTop,
      B * count n k m < k) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨n,hn,B,hB⟩ := (test.and_eventually (LinearCount.integer hp h m)).exists
  obtain ⟨k,hk,he⟩ := ((hn B).and_eventually hB).exists
  exact hk.not_ge he

theorem local_test (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (test : ∀ q : ℝ, 98/1049 < q → q < 7973/50000 →
      ∃ a b : ℝ, a < q ∧ q < b ∧ ∃ m : ℕ, ∃ᶠ n in atTop,
        ∀ B : ℕ, ∃ᶠ k in atTop, B * (restricted n k m a b).card < k) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨r,_,ha,hb,he⟩ := LinearCount.necessary hp h
  obtain ⟨a,b,hl,hu,m,ht⟩ := test _ ha hb
  obtain ⟨n,hn,B,hB⟩ := (ht.and_eventually (he a b hl hu m)).exists
  obtain ⟨k,hk,hk'⟩ := ((hn B).and_eventually hB).exists
  exact hk.not_ge hk'

end
end Theory.KitaevCut.LinearCount
