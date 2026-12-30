import RenewalLink

/-!
# A summable error at each end suffices

An identity on formal series gives a uniform estimate at every length.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open Finset KitaevLimit
noncomputable section

def Summed (f : Series) : Prop := Summable (fun n => size n f)

variable {e α : ℝ} {W b c : Series}

theorem left_bound (W : Series) {B : Series} (h : Summed B) (n : ℕ) :
    size n (B ⋆ᵣ trial W) ≤ (∑' i, size i B) * size n (trial W) := by
  refine (size_mul ..).trans ?_
  have ht := h.sum_le_tsum (range (n+1)) (fun i _ => size_nonneg i B)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (size_nonneg n (trial W)))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left (trial_mono W (Nat.sub_le n k)) (size_nonneg k B)

theorem right_bound (W : Series) {C : Series} (h : Summed C) (n : ℕ) :
    size n (trial W ⋆ᵣ C) ≤ (∑' i, size i C) * size n (trial W) := by
  refine (size_mul ..).trans ?_
  have ht := h.sum_le_tsum (range (n+1)) (fun i _ => size_nonneg i C)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (size_nonneg n (trial W)))
  rw [← sum_range_reflect (fun i => size i C), Nat.add_sub_cancel, Finset.sum_mul]
  apply sum_le_sum
  intro k hk
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (trial_mono W (Nat.le_of_lt_succ (mem_range.mp hk)))
    (size_nonneg _ _)

theorem all_lengths (h : Solves e W b c) (hL : Summed (leftTerm e b))
    (hR : Summed (rightTerm c)) (n : ℕ) :
    size n (charge e (trial W)) ≤
      ((∑' i, size i (leftTerm e b)) + ∑' i, size i (rightTerm c)) * size n (trial W) := by
  rw [cancellation h, _root_.add_mul]
  exact (size_sub ..).trans (add_le_add (left_bound W hL n) (right_bound W hR n))

theorem of_blocks (he : 0 < e) (ha : 0 < α) (hb : α < 1/2)
    (hr : 1-α = α*(1+e)) (h : Solves e W b c) (hL : Summed (leftTerm e b))
    (hR : Summed (rightTerm c)) : densityE α = 0 :=
  uniform_zero he ha hb hr (trial W) (fun n => trial_pos n W) (all_lengths h hL hR)

end
end Theory.KitaevCut.Renewal
