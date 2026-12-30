import PropagationCut

/-!
# A uniform bound on the error in the contact inequality

The only expectations needed are single flips and products of three
flips. The signed eigenvalue cancels the normalization in each bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def allowance (t : ℝ) (m : ℕ) : ℝ :=
  4*(1+t) * (m * (7 * cost t (m+1)))

theorem cost_mono (ht : 0 < t) (h : i ≤ j) : cost t i ≤ cost t j :=
  mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr h) _) (by positivity)

theorem cost_nonneg (ht : 0 < t) (i : ℕ) : 0 ≤ cost t i := by
  unfold cost
  positivity

theorem allowance_nonneg (ht : 0 < t) (m : ℕ) : 0 ≤ allowance t m := by
  unfold allowance cost
  positivity

variable {u : Cube n → ℝ}

theorem envelope_bound (ht : 0 < t) (hr : 0 ≤ r) (hrt : r ≤ t)
    (hu : Good (charge t r n) u s) (hi : i < m) (hj : j < m) (hm : m+1 < n) :
    s * (bit n i *ᵥ u ⬝ᵥ (envelope n j *ᵥ u)) ≤ 7 * cost t (m+1) := by
  have hi' : i < n := by omega
  have h1 := expectation (charge_tr ht r n) hu (anti_bit ht hr hrt hi')
  have h2 := expectation (charge_tr ht r n) hu
    (anti_edge ht hr hrt hi' (show j+1 < n by omega))
  have h3 := expectation (charge_tr ht r n) hu
    (anti_edge ht hr hrt hi' (show j+1+1 < n by omega))
  rw [← symm_dot (bit_tr n i),envelope,add_mulVec,add_mulVec,one_mulVec,
    mulVec_add,mulVec_add,mulVec_mulVec,mulVec_mulVec,dotProduct_add,dotProduct_add]
  linarith only [h1,h2,h3,cost_mono ht (by omega : i ≤ m+1),
    cost_mono ht (by omega : j ≤ m+1),cost_mono ht (by omega : j+1 ≤ m+1),
    cost_mono ht (by omega : j+1+1 ≤ m+1),cost_nonneg ht (m+1)]

theorem strip_bound (ht : 0 < t) (hr : 0 ≤ r) (hrt : r ≤ t)
    (hs : 0 ≤ s) (hu : Good (charge t r n) u s) (hi : i < m) (hm : m+1 < n) :
    s * (u ⬝ᵥ (rest t r n m (-(s^2)) *ᵥ (bit n i *ᵥ u))) ≤ allowance t m := by
  have hu' : 0 ≤ u := hu.nonneg
  have h : strip t r n m *ᵥ u ≤
      ((4*(1+t)) • (∑ j ∈ Finset.range m, envelope n j)) *ᵥ u :=
    fun x => dotProduct_le_dotProduct_of_nonneg_right
      (strip_upper ht hrt (by omega : m < n) x) hu'
  rw [rest_bit ht hu hi (by omega),symm_dot (bit_tr n i)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (dotProduct_le_dotProduct_of_nonneg_left h (bit_pos hu' i)) hs)
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,mul_left_comm,allowance]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Matrix.sum_mulVec,dotProduct_sum,Finset.mul_sum]
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range m) (fun j hj =>
      envelope_bound ht hr hrt hu hi (Finset.mem_range.mp hj) hm)

end
end Theory.KitaevCut.Propagation
