import WalkInteger

/-!
# Controlling a scalar return probability by the top eigenvalue
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Return
open Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

theorem contraction (hr : 0 < r) (hs : Aᵀ = A)
    (hp : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x))
    (hb : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ r * (x ⬝ᵥ x)) (x : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ r^2 * (x ⬝ᵥ x) := by
  have h := hp (A *ᵥ x - r • x)
  simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,symm_dot hs x (A *ᵥ x)] at h
  apply le_of_mul_le_mul_left _ hr
  linarith only [h,hb (A *ᵥ x),mul_le_mul_of_nonneg_left (hb x) (sq_nonneg r)]

theorem iter_le (hr : 0 < r) (hs : Aᵀ = A)
    (hp : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x))
    (hb : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ r * (x ⬝ᵥ x))
    {x : ι → ℝ} (hx : x ⬝ᵥ x = 1) (m : ℕ) :
    (A^m *ᵥ x) ⬝ᵥ (A^m *ᵥ x) ≤ r^(2*m) := by
  induction m with
  | zero => simp [hx]
  | succ m ih =>
    rw [pow_succ' A,← mulVec_mulVec,Nat.mul_succ,pow_add,mul_comm _ (r^2)]
    exact (contraction hr hs hp hb _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg r))

theorem iter_ge {A : Mat n} (hs : Aᵀ = A) {u x : Cube n → ℝ}
    (hr : 0 < r) (he : A *ᵥ u = r • u) (hw : u ⬝ᵥ u = 1)
    (hc : 1 ≤ (2:ℝ)^n * (u ⬝ᵥ x)^2) (m : ℕ) :
    r^(2*m) ≤ (2:ℝ)^n * ((A^m *ᵥ x) ⬝ᵥ (A^m *ᵥ x)) := by
  have h := InverseMoment.projection hw (A^m *ᵥ x)
  rw [retained hs he,mul_pow,pow_right_comm r] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (pow_nonneg (by norm_num) n))
  rw [mul_left_comm,pow_mul]
  exact le_mul_of_one_le_right (by positivity) hc

end
end Theory.KitaevCut.Return
