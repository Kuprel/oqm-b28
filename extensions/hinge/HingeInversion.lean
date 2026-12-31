import HingeChange

/-!
# An exact pair of witnesses for each failing length
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Hinge
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Polynomial

def Reversal (n k : ℕ) := ∃ i j, i < j ∧ j ≤ 2*k ∧
  (crossed n k).coeff (i+1) < (straight n k).coeff i ∧
  (straight n k).coeff j < (crossed n k).coeff (j+1)

theorem last (n k : ℕ) : rightCount n k (2*k+1) = 0 :=
  natDegree_le_iff_coeff_eq_zero.mp (crossed_degree n k) _ (Nat.lt_succ_self _)

theorem pivot_of_clean (h : ¬ Reversal n k) : Once n k := by
  have avoid : ∀ i j, i < j → j ≤ 2*k+1 →
      rightCount n k i < leftCount n k i → rightCount n k j ≤ leftCount n k j := by
    intro i j hij hj hi
    by_contra! hh
    obtain _|i := i
    · simp [leftCount] at hi
    obtain _|j := j
    · omega
    apply h
    exact ⟨i,j,by omega,by omega,by simpa only [rightCount,leftCount,coeff_X_mul] using hi,
      by simpa only [rightCount,leftCount,coeff_X_mul] using hh⟩
  by_cases he : ∃ i, i ≤ 2*k+1 ∧ rightCount n k i < leftCount n k i
  · obtain ⟨hd,hm⟩ := Nat.find_spec he
    refine ⟨Nat.find he,hd,?_,?_⟩
    · intro i hi hl
      exact le_of_not_gt fun hh => hi.not_ge (Nat.find_min' he ⟨hl,hh⟩)
    intro i hi hl
    rcases hi.eq_or_lt with h0|h0
    · exact h0 ▸ hm.le
    exact avoid _ i h0 hl hm
  refine ⟨2*k+1,le_rfl,?_,?_⟩
  · intro i _ hi
    exact le_of_not_gt fun hh => he ⟨i,hi,hh⟩
  intro i hi hl
  rw [hi.antisymm hl |>.symm,last]
  exact Nat.zero_le _

theorem once_iff (n k : ℕ) : Once n k ↔ ¬ Reversal n k := by
  refine ⟨?_,pivot_of_clean⟩
  rintro ⟨m,_,hl,hr⟩ ⟨i,j,hij,hk,hi,hj⟩
  by_cases h : i+1 < m
  · have h1 := hl _ h (by omega)
    rw [leftCount,rightCount,coeff_X_mul] at h1
    exact hi.not_ge h1
  have h1 := hr (j+1) (by omega) (by omega)
  rw [leftCount,rightCount,coeff_X_mul] at h1
  exact hj.not_ge h1

end
end Theory.KitaevCut.Hinge
