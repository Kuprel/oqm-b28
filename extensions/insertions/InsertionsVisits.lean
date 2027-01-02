import InsertionsPowers

/-! Remove all paths containing a mark and bound what remains of the difference. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Insertions
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}

theorem nonneg_singles (n : ℕ) : 0 ≤ singles n := by
  intro u
  simp only [singles, Pi.zero_apply]
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem visits_nn (hs : 0 ≤ s) (n k : ℕ) : 0 ≤ visits s n k := by
  unfold visits
  exact Finset.sum_nonneg fun i _ => positive_vec
    (positive_pow (pos_mat hs n) i) (nonneg_singles n)

theorem visits_mono (hs : 0 ≤ s) (n k : ℕ) : visits s n k ≤ visits s n (k+1) := by
  rw [visits,visits,Finset.sum_range_succ]
  exact le_add_of_nonneg_right (positive_vec (positive_pow (pos_mat hs n) k) (nonneg_singles n))

theorem visit_step (s : ℝ) (n k : ℕ) :
    visits s n (k+1) = singles n + mat s n *ᵥ visits s n k := by
  unfold visits
  rw [Finset.sum_range_succ',mulVec_sum]
  simp only [pow_zero,one_mulVec,mulVec_mulVec,pow_succ' (mat s n),add_comm]

theorem visit_diff (s : ℝ) (n k : ℕ) :
    visits s n (k+1) - visits 0 n (k+1) =
    marks s n *ᵥ visits s n k + mat 0 n *ᵥ (visits s n k - visits 0 n k) := by
  rw [visit_step,visit_step,split_mat s,add_mulVec,mulVec_sub]
  abel

theorem compare (hs : 0 ≤ s) (n k : ℕ) :
    visits s n k - visits 0 n k ≤ first s n k *ᵥ visits s n k := by
  induction k with
  | zero => simp [visits]
  | succ k ih =>
    rw [visit_diff]
    refine le_trans ?_ (order_vec (pos_first hs n (k+1)) (visits_mono hs n k))
    rw [first_step,add_mulVec,← mulVec_mulVec]
    exact add_le_add le_rfl (order_vec (pos_mat le_rfl n) ih)

end
end Theory.KitaevPauli.Ring.Insertions
