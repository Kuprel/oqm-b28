import VoterCompare

/-!
# Single transition from the timing of a directed step
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Voter
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Polynomial
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

/-- The number of free moves in a square test, excluding the directed step. -/
def free (n : ℕ) : ℕ := (n+3)^2 - 1

theorem free_length (n : ℕ) : free n + 1 = (n+3)^2 := by
  unfold free
  apply Nat.sub_add_cancel
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

def Allowance (n k : ℕ) : Prop :=
  ∀ j, 3 ≤ j → j < k →
    (∑ i ∈ Finset.range (k+1), pairWays n k i j) ≤
      (k+1) * (pairWays n k 0 j + 2^(n+2) * ret n k j)

def First (n k : ℕ) : Prop :=
  ∀ j, 3 ≤ j → j ≤ k → ∀ i ≤ k, ways n k i j ≤ ways n k 0 j

def Earlier (n k : ℕ) : Prop :=
  ∀ j, 3 ≤ j → j ≤ k → ∀ i < k, ways n k (i+1) j ≤ ways n k i j

theorem Earlier.first (h : Earlier n k) : First n k := by
  intro j hj ht i hi
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact (h j hj ht i hi).trans (ih (by omega))

theorem First.average (h : First n k) (hj : 3 ≤ j) (ht : j < k) :
    (∑ i ∈ Finset.range (k+1), pairWays n k i j) ≤ (k+1)*pairWays n k 0 j := by
  calc
    _ ≤ ∑ _i ∈ Finset.range (k+1), pairWays n k 0 j := by
      apply Finset.sum_le_sum
      intro i hi
      have hh : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact Nat.add_le_add (h (j+1) (by omega) ht i hh) (h j hj ht.le i hh)
    _ = _ := by simp

theorem First.allowance (h : First n k) : Allowance n k :=
  fun _ hj ht => (h.average hj ht).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem allowance_iff (n k : ℕ) : Allowance n k ↔ Adjacent n (k+1) := by
  rw [← tail_iff]
  constructor
  · intro h j hj ht
    cases j with
    | zero => omega
    | succ j => exact (comparison_iff n (show j < k by omega)).mpr (h j (by omega) (by omega))
  intro h j hj ht
  exact (comparison_iff n ht).mp (h (j+1) (by omega) (by omega))

theorem single_of_allowance (h : ∀ m, ∃ n ≥ m, Allowance n (free n))
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_counts _ hp hpos
  intro m
  obtain ⟨n,hn,he⟩ := h m
  exact ⟨n,hn,free_length n ▸ (allowance_iff n _).mp he⟩

theorem single_of_first (h : ∀ m, ∃ n ≥ m, First n (free n))
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_allowance _ hp hpos
  intro m
  obtain ⟨n,hn,he⟩ := h m
  exact ⟨n,hn,he.allowance⟩

theorem single_of_earlier (h : ∀ m, ∃ n ≥ m, Earlier n (free n))
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_first _ hp hpos
  intro m
  obtain ⟨n,hn,he⟩ := h m
  exact ⟨n,hn,he.first⟩

end
end Theory.KitaevPauli.Ring.Voter
