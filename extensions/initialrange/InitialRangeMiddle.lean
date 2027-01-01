import InitialRangeStrict
import TerminalMiddle

/-!
# The remaining interval of adjacent comparisons on square-length walks
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InitialRange
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward WalkGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def Interior (n : ℕ) :=
  ∀ j : ℕ, 6 ≤ j → n+3 < 1000*(j-1) → 12*j < 11*(n+3)^2 →
    (j+1) * count n ((n+3)^2) (j+1) ≤ (2*(n+3)^2-j) * count n ((n+3)^2) j

theorem interior_iff (n : ℕ) : Interior n ↔ Adjacent n ((n+3)^2) := by
  rw [← Terminal.middle_iff]
  refine ⟨fun h j hj hk => ?_,fun h j hj _ hk => h j hj hk⟩
  by_cases hc : n+3 < 1000*(j-1)
  · exact h j hj hc hk
  have he := square n (j-1) (le_of_not_gt hc)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at he
  exact he.le

theorem single_of_interior (h : ∀ m, ∃ n ≥ m, Interior n)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_counts _ hp hpos
  intro m
  obtain ⟨n,hn,he⟩ := h m
  exact ⟨n,hn,(interior_iff n).mp he⟩

end
end Theory.KitaevPauli.Ring.InitialRange
