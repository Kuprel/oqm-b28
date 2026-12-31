import SlideWard

/-!
# The absolute value of one signed term after insertion
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Slide
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix Walsh
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem odd_bound (hi : i ≤ n) (x y : Vec n) (h : ∀ a, |x a| ≤ y a) (j : Cube (n+1)) :
    |oddSlot i x j| ≤ slot true i y j := by
  induction n generalizing i with
  | zero =>
    obtain rfl := Nat.le_zero.mp hi
    cases j with
    | inl j => exact abs_zero.le
    | inr j => exact h _
  | succ n ih =>
    cases i with
    | zero =>
      cases j with
      | inl j => exact abs_zero.le
      | inr j => exact h _
    | succ i =>
      cases j with
      | inl j =>
        exact ih (Nat.le_of_succ_le_succ hi) (kept x) (kept y) (fun k => h (Sum.inl k)) j
      | inr j =>
        change |-oddSlot i (added x) j| ≤ slot true i (added y) j
        rw [abs_neg]
        exact ih (Nat.le_of_succ_le_succ hi) (added x) (added y) (fun k => h (Sum.inr k)) j

theorem odd_sum (i : ℕ) (f : ℕ → Vec n) (m : ℕ) :
    oddSlot i (∑ j ∈ range m, f j) = ∑ j ∈ range m, oddSlot i (f j) := by
  induction m with
  | zero => simp only [range_zero,sum_empty];simpa using odd_scale i (0:ℝ) (f 0)
  | succ m ih => rw [sum_range_succ,odd_add,ih,sum_range_succ]

def baseAt (i : ℕ) (u : Vec n) (v : Vec (n+1)) := slot false i u ⬝ᵥ v
def stepAt (i : ℕ) (u : Vec n) (v : Vec (n+1)) := slot true i (shift i u) ⬝ᵥ v

variable {u : Vec n} {v : Vec (n+1)}

theorem one_flip (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) (j : ℕ) :
    slot true i (shift j u) ⬝ᵥ v ≤ baseAt i u v := by
  obtain ⟨k,hk⟩ := slot_shift true hi j u
  rw [hk,← shift_insert hi]
  exact (((slot_below hi ht hu).shift i).shift k).main hr hv

theorem direction_term (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) (j : ℕ) :
    |oddSlot i (FarSign.act n j u) ⬝ᵥ v| ≤ baseAt i u v := by
  refine le_trans ?_ (one_flip hi ht hr hu hv j)
  unfold dotProduct
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun k _ => ?_)
  rw [abs_mul,abs_of_nonneg (hv.nonneg k)]
  refine mul_le_mul_of_nonneg_right (odd_bound hi _ _ ?_ k) (hv.nonneg k)
  intro z
  simp only [FarSign.act,abs_mul,FarSign.sign_abs,one_mul,abs_of_nonneg (hu.nonneg _)]
  exact le_rfl

theorem direction_full (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    |oddSlot i (direction n *ᵥ u) ⬝ᵥ v| ≤ ((n:ℝ)+1)*baseAt i u v := by
  have e : direction n *ᵥ u = ∑ j ∈ range (n+1), FarSign.act n j u := by
    funext z
    rw [Finset.sum_apply,FarSign.direction_apply]
  rw [e,odd_sum,sum_dotProduct]
  refine le_trans (abs_sum_le_sum_abs _ _)
    ((sum_le_sum (s := range (n+1)) (fun j _ => direction_term hi ht hr hu hv j)).trans ?_)
  simp

end
end Theory.KitaevCut.Slide
