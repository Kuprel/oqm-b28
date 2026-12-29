import DepthLayout

set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

theorem blk_move {s B : ℕ} (hs : 2 ≤ s) (n k : ℕ) (i : ℤ) (x : ℕ) :
    |blkD s B i x - blkD s B i (x ^^^ msk n k)| ≤ 13/800 := by
  unfold blkD
  split_ifs
  · norm_num
  · rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (show (0:ℝ) < 800 by norm_num)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact (few (n := n) (S := s+871*i.toNat) (k := k) (nr := 800) (r := 12) (by omega) x).trans (by norm_num)
  · norm_num

theorem con_move {s B : ℕ} (hs : 2 ≤ s) (n k : ℕ) : ∀ j (i : ℤ) (x : ℕ),
    |conD s B j i x - conD s B j i (x ^^^ msk n k)| ≤ 13/(800*2^j)
  | 0, i, x => by simpa [conD] using blk_move (B := B) hs n k i x
  | j+1, i, x => by
    rw [conSuccD, conSuccD, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num),
      pow_succ, ← mul_assoc, ← div_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rcases two_conD (B := B) hs n k j (show 2*i ≠ 2*i+1 by omega) x with l | r
    · rw [l, add_sub_add_left_eq_sub]
      exact con_move hs n k j (2*i+1) x
    · rw [r, add_sub_add_right_eq_sub]
      exact con_move hs n k j (2*i) x

end
end Theory.KitaevCut.Window
