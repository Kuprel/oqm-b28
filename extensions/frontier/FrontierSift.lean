import FrontierGrid

/-!
# First failing and last passing indices
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Frontier
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

def accepted (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (ceilingIndex n+1)).filter (High n)

def rejected (n : ℕ) : Finset ℕ := by
  classical
  exact insert (ceilingIndex n+1)
    ((Finset.range (ceilingIndex n+1)).filter fun j => ¬ High n j)

theorem in_accepted : j ∈ accepted n ↔ j ≤ ceilingIndex n ∧ High n j := by
  classical
  simp [accepted]

theorem in_rejected : j ∈ rejected n ↔
    j = ceilingIndex n+1 ∨ (j ≤ ceilingIndex n ∧ ¬ High n j) := by
  classical
  simp [rejected]

theorem accepted_nonempty (n : ℕ) : (accepted n).Nonempty :=
  ⟨0,in_accepted.mpr ⟨Nat.zero_le _,high_short (by simp) (by simp)⟩⟩

theorem rejected_nonempty (n : ℕ) : (rejected n).Nonempty :=
  ⟨_,in_rejected.mpr (.inl rfl)⟩

def lastPass (n : ℕ) := (accepted n).max' (accepted_nonempty n)
def firstFail (n : ℕ) := (rejected n).min' (rejected_nonempty n)

theorem lastPass_mem (n : ℕ) : lastPass n ∈ accepted n :=
  Finset.max'_mem (accepted n) (accepted_nonempty n)

theorem firstFail_mem (n : ℕ) : firstFail n ∈ rejected n :=
  Finset.min'_mem (rejected n) (rejected_nonempty n)

theorem pass_le (h : j ∈ accepted n) : j ≤ lastPass n := Finset.le_max' _ _ h
theorem fail_le (h : j ∈ rejected n) : firstFail n ≤ j := Finset.min'_le _ _ h

theorem ends_order (n : ℕ) : firstFail n ≤ lastPass n + 1 := by
  have ht := (in_accepted.mp (lastPass_mem n)).1
  refine fail_le (in_rejected.mpr ?_)
  rcases ht.eq_or_lt with h|h
  · exact .inl (by rw [h])
  · refine .inr ⟨h,fun hh => ?_⟩
    exact (Nat.not_succ_le_self _) (pass_le (in_accepted.mpr ⟨h,hh⟩))

theorem test_of_pass (hj : j ∈ accepted n) : Test n (point n j) := by
  rw [Test,at_point]
  exact (in_accepted.mp hj).2

theorem pass_of_zero (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hz : densityE α = 0) (n : ℕ) :
    Central.index n α ∈ accepted n := in_accepted.mpr ⟨at_ceiling ha.1 n,pass ha hz n⟩

theorem fail_of_test (ha : (11/24:ℝ) ≤ α) (h : ¬ Test n α) :
    Central.index n α ∈ rejected n := in_rejected.mpr (.inr ⟨at_ceiling ha n,h⟩)

theorem positive_of_fail (hj : j ∈ rejected n) (hl : j ≤ ceilingIndex n) :
    0 < densityE (point n j) := by
  have hp := point_mem hl
  apply (density_nonneg ⟨by linarith [hp.1],hp.2⟩).lt_of_ne
  intro he
  have ha := (in_accepted.mp (pass_of_zero hp he.symm n)).2
  rw [at_point] at ha
  exact ((in_rejected.mp hj).resolve_left (by omega)).2 ha

end
end Theory.KitaevPauli.Ring.Frontier
