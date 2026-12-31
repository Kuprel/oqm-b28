import TerminalTwelfth
import ForwardConclusion

/-!
# Only the middle indices remain in the adjacent-count test
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Terminal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def Middle (n k : ℕ) : Prop :=
  ∀ j : ℕ, 6 ≤ j → 12*j < 11*k →
    (j+1)*count n k (j+1) ≤ (2*k-j)*count n k j

theorem middle_iff (n k : ℕ) : Middle n k ↔ Adjacent n k := by
  rw [← Forward.remaining_iff]
  refine ⟨fun h j hj hk => ?_,fun h j hj hk => h j hj (by omega)⟩
  by_cases he : 12*j < 11*k
  · exact h j hj he
  exact (last_twelfth n hk (le_of_not_gt he)).le

theorem single_of_middle (h : ∀ m, ∃ n ≥ m, Middle n ((n+3)^2))
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_counts _ hp hpos
  intro m
  obtain ⟨n,hn,he⟩ := h m
  exact ⟨n,hn,(middle_iff n _).mp he⟩

end
end Theory.KitaevPauli.Ring.Terminal
