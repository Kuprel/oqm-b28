import SusceptibilityLimit

/-!
# A finite comparison valid at any first coefficient

The trial vector is (u, r z). Applying the signed charge is especially
simple since the linear solve gives (B+s) z = u.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Susceptibility
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def candidate (t r : ℝ) (n : ℕ) : Cube (n+2) → ℝ :=
  Sum.elim (u t n) (r • response t n)

theorem candidate_vec (ht : 0 < t) (r : ℝ) (n : ℕ) :
    insertSite t r (n+1) *ᵥ candidate t r n =
    Sum.elim (value t n • u t n + r^2 • response t n)
      (value t n • (r • response t n)) := by
  rw [insert_eq ht,candidate]
  erw [fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,smul_mulVec,one_mulVec,(ground ht n).eig,
    sub_mulVec,neg_mulVec,mulVec_smul]
  apply congrArg₂ Sum.elim
  · module
  have a := reverse_response ht n
  rw [reversed,add_mulVec,smul_mulVec] at a
  rw [← a]
  module

theorem candidate_size (ht : 0 < t) (r : ℝ) (n : ℕ) :
    candidate t r n ⬝ᵥ candidate t r n =
      1 + r^2 * (response t n ⬝ᵥ response t n) := by
  rw [candidate]
  erw [dot_sum]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,(ground ht n).unit,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem candidate_cost (ht : 0 < t) (r : ℝ) (n : ℕ) :
    q (insertSite t r (n+1)) (candidate t r n) =
      total t (n+1) * (1 + r^2 * (response t n ⬝ᵥ response t n)) +
        r^2 * (loss t n + r^2 * (response t n ⬝ᵥ response t n)) := by
  rw [q,candidate_vec ht,← value_sq ht,loss_eq ht]
  erw [dot_sum]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,(ground ht n).unit,
    dotProduct_comm (response t n) (u t n)]
  ring

theorem trial_bound (ht : 0 < t) (hr : 0 ≤ r) (n : ℕ) :
    (inserted t r (n+1) - total t (n+1)) *
      (1 + r^2 * (response t n ⬝ᵥ response t n)) ≤
    r^2 * (loss t n + r^2 * (response t n ⬝ᵥ response t n)) := by
  have a := (state_good ht hr (n+1)).least (candidate t r n)
  rw [candidate_cost ht,candidate_size ht] at a
  unfold inserted
  linarith only [a]

theorem improve (ht : 0 < t) (hr : 0 ≤ r) (n : ℕ) :
    deficit t r n ^ 2 ≤ inserted t r n - total t n := by
  have ha := sub_nonneg.mpr (deficit_bounds ht hr n).2
  have h := trial ht hr ha n
  have hi := inserted_mono ht le_rfl ha n
  rw [inserted_zero ht] at hi
  linarith only [hi,h]

theorem gain_bound (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    (inserted t r (n+1) - total t (n+1))/r^2 ≤
      loss t n + (r/(2*t))^2 := by
  have h := (sq_nonneg _).trans (improve ht hr.le (n+1))
  have a := mul_nonneg h (mul_nonneg (sq_nonneg r) (dot_self_nonneg (response t n)))
  refine le_trans (b := loss t n + r^2*(response t n ⬝ᵥ response t n)) ?_ (add_le_add le_rfl (show r^2 *
    (response t n ⬝ᵥ response t n) ≤ (r/(2*t))^2 by
    rw [div_pow]
    apply (le_div_iff₀ (by positivity : 0 < (2*t)^2)).mpr
    linarith only [mul_le_mul_of_nonneg_left (response_bound ht n) (sq_nonneg r)]))
  apply (div_le_iff₀ (by positivity : 0 < r^2)).mpr
  linarith only [trial_bound ht hr.le n,a]

theorem relative_le (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    (deficit t r (n+1) / r)^2 ≤ loss t n + (r/(2*t))^2 := by
  rw [div_pow]
  exact (div_le_div_of_nonneg_right (improve ht hr.le _) (sq_nonneg _)).trans
    (gain_bound ht hr n)

end
end Theory.KitaevCut.Susceptibility
