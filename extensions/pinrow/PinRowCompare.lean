import PinRowOrder

/-!
# Passing from the integer comparison to the ground line
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PinRow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem term_sum (n k : ℕ) (t r : ℝ) :
    (∑ i ∈ range (k+1), ∑ j ∈ range (k+1), (term n k t r i j + term n k t r j i)) =
      2 * (countSum t k (total n k) * countSum r k (home n k)) := by
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => term n k t r j i),← two_mul]
  simp only [term,countSum,sum_mul,mul_sum]
  exact sum_comm

theorem row_bound (ht : 0 < t) (htr : t < r) (hK : 1 ≤ K) (rule : Rule n k K) :
    countSum t k (total n k) * countSum r k (home n k) ≤
      K*(countSum r k (total n k) * countSum t k (home n k)) := by
  have h := sum_le_sum (s := range (k+1)) fun i hi => sum_le_sum (s := range (k+1)) fun j hj =>
    paired ht htr hK rule (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
  simp only [← Finset.mul_sum,term_sum] at h
  linarith only [h]

theorem count_total (n k : ℕ) (t : ℝ) :
    countSum t k (total n k) = countSum t k (home n k) + countSum t k (away n k) := by
  simp [countSum,total,mul_add,sum_add_distrib]

theorem total_ratio (ht : 0 < t) (n k : ℕ) :
    1 + odds (steps t n k) = countSum t k (total n k) / countSum t k (home n k) := by
  rw [steps_odds,count_total,add_div,div_self (sum_positive ht n k).ne']

theorem walk_bound (ht : 0 < t) (htr : t < r) (hK : 1 ≤ K) (rule : Rule n k K) :
    1 + odds (steps t n k) ≤ K * (1 + odds (steps r n k)) := by
  rw [total_ratio ht,total_ratio (ht.trans htr),← mul_div_assoc,
    div_le_div_iff₀ (sum_positive ht n k) (sum_positive (ht.trans htr) n k),mul_assoc K]
  exact row_bound ht htr hK rule

def Valid (n : ℕ) (K : ℝ) := 1 ≤ K ∧ ∃ᶠ k in atTop, Rule n (2*k) K

theorem line_bound {u v : Vec n} (ht : 0 < t) (htr : t < r)
    (hu : Good (D t n) u a) (hv : Good (D r n) v b) (h : Valid n K) :
    1 + odds u ≤ K * (1 + odds v) := by
  have h₁ := (odds_limit ht hu).const_add 1
  have h₂ := ((odds_limit (ht.trans htr) hv).const_add 1).const_mul K
  by_contra! h₃
  obtain ⟨k,hk,he⟩ := (h.2.and_eventually (h₂.eventually_lt h₁ h₃)).exists
  exact (walk_bound ht htr h.1 hk).not_gt he

theorem no_two_roots (ht : 0 < t) (htr : t < r)
    (hx : (D t n).det = 0) (hy : (D r n).det = 0) (h : Valid n 1) : False := by
  obtain ⟨u,hu⟩ := root_witness ht hx
  obtain ⟨v,hv⟩ := root_witness (ht.trans htr) hy
  have hh := line_bound ht htr hu hv h
  have h₁ := mode_identity ht hu
  have h₂ := mode_identity (ht.trans htr) hv
  have hq : 0 < 1 + odds v := pos_of_mul_pos_right (by linarith only [h₂] : 0 < r*(1+odds v))
    (ht.trans htr).le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hh ht.le,mul_lt_mul_of_pos_right htr hq]

end
end Theory.KitaevCut.PinRow
