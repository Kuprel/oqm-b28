import PinRowTable

/-!
# Evaluating the two generating polynomials
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PinRow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem column_next (n k j : ℕ) :
    readCol (column n (k+1) (j+1)) =
      realOf (natural n) *ᵥ readCol (column n k (j+1)) +
        realOf (marked n) *ᵥ readCol (column n k j) := by
  rw [column,read_add,read_apply,read_apply]

theorem steps_eq (t : ℝ) (n k : ℕ) :
    steps t n k = ∑ j ∈ range (k+1), t^j • readCol (column n k j) := by
  induction k with
  | zero => simp [steps,column_start]
  | succ k ih =>
    have e : steps t n (k+1) = walk n t *ᵥ steps t n k := by
      rw [steps,steps,pow_succ',mulVec_mulVec]
    rw [e,ih,split_walk,add_mulVec,smul_mulVec,Matrix.mulVec_sum,Matrix.mulVec_sum,
      Finset.smul_sum]
    simp only [mulVec_smul,smul_smul,← pow_succ']
    have ha : ∑ j ∈ range (k+1), t^j • (realOf (natural n) *ᵥ readCol (column n k j)) =
        ∑ j ∈ range (k+2), t^j • (realOf (natural n) *ᵥ readCol (column n k j)) := by
      rw [sum_range_succ _ (k+1),column_high (Nat.lt_succ_self k)]
      have h : readCol (0 : Col n) = 0 := by funext i;simp [readCol]
      rw [h,mulVec_zero,smul_zero,add_zero]
    rw [ha,sum_range_succ' _ (k+1),sum_range_succ' _ (k+1)]
    simp only [column_next,smul_add,sum_add_distrib,pow_zero,one_smul]
    rw [show readCol (column n (k+1) 0) =
      realOf (natural n) *ᵥ readCol (column n k 0) by rw [column,read_apply]]
    abel

theorem single_sum (m : ℕ) (x : ℕ → Vec n) :
    singleSum (∑ j ∈ range m, x j) = ∑ j ∈ range m, singleSum (x j) := by
  induction n with
  | zero => simp [singleSum]
  | succ n ih =>
    rw [single_step]
    have h : kept (∑ j ∈ range m, x j) = ∑ j ∈ range m, kept (x j) := by
      funext y
      rw [Finset.sum_apply]
      exact Finset.sum_apply (Sum.inl y) _ _
    rw [h,ih]
    simp only [single_step,sum_add_distrib]
    exact congrArg (_ + ·) (Finset.sum_apply (Sum.inr (vac n)) _ _)

def countSum (t : ℝ) (k : ℕ) (w : ℕ → ℕ) := ∑ j ∈ range (k+1), t^j * w j

theorem steps_home (n k : ℕ) (t : ℝ) :
    steps t n k (vac n) = countSum t k (home n k) := by
  rw [steps_eq,Finset.sum_apply]
  rfl

theorem steps_away (n k : ℕ) (t : ℝ) :
    singleSum (steps t n k) = countSum t k (away n k) := by
  rw [steps_eq,single_sum]
  simp only [single_scale,read_single]
  rfl

theorem sum_positive (ht : 0 < t) (n k : ℕ) : 0 < countSum t k (home n k) := by
  apply Finset.sum_pos'
  · intro i _
    positivity
  · exact ⟨0,mem_range.mpr (by omega),mul_pos (by positivity) (by exact_mod_cast home_pos n k)⟩

theorem steps_odds (n k : ℕ) (t : ℝ) :
    odds (steps t n k) = countSum t k (away n k) / countSum t k (home n k) := by
  rw [odds,steps_home,steps_away]

end
end Theory.KitaevCut.PinRow
