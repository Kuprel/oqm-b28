import ForwardFive

/-!
# The first six adjacent comparisons

Only indices from six onward enter the remaining hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevPauli.Ring.Forward
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem first_six (n k : ℕ) :
    count n k 1 = 2*k*count n k 0 ∧
    ∀ j : ℕ, 0 < j → j ≤ 5 → j ≤ k →
      (j+1)*count n k (j+1) < (2*k-j)*count n k j := by
  refine ⟨first n k,?_⟩
  intro j hj hm hl
  by_cases ht : j ≤ 3
  · exact strict_counts n hj ht hl
  have h : 0 < R n k j := by
    rcases show j = 4 ∨ j = 5 by omega with rfl|rfl
    · exact four_positive n k hl
    exact five_positive n k hl
  rw [R,lt_div_iff₀ (base_pos ..),zero_mul,excess,sub_pos] at h
  have he : (2*(k:ℝ)-j) = ((2*k-j:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [he] at h
  unfold allC at h
  exact_mod_cast h

def Remaining (n k : ℕ) : Prop :=
  ∀ j : ℕ, 6 ≤ j → j < k → (j+1)*count n k (j+1) ≤ (2*k-j)*count n k j

theorem remaining_iff (n k : ℕ) : Remaining n k ↔ Adjacent n k := by
  refine ⟨fun h j hj => ?_,fun h j _ hj => h j hj⟩
  by_cases he : j = 0
  · simp [he,first]
  by_cases ht : j ≤ 5
  · exact ((first_six n k).2 j (by omega) ht hj.le).le
  exact h j (by omega) hj

theorem through_six (n : ℕ) (h : k ≤ 6) : Adjacent n k :=
  (remaining_iff n k).mp fun _ _ _ => by omega

theorem single_of_remaining (h : ∀ m, ∃ n ≥ m, Remaining n ((n+3)^2))
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_counts _ hp hpos
  intro m
  obtain ⟨n,hn,he⟩ := h m
  exact ⟨n,hn,(remaining_iff n _).mp he⟩


end
end Theory.KitaevPauli.Ring.Forward
