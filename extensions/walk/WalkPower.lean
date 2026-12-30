import MomentPair

/-!
# An elementary estimate for a fixed number of power iterations
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevCut.Walk
open Splice _root_.Theory.KitaevCut.Localization Descent Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {x : ι → ℝ}

theorem backward (hs : Aᵀ = A) (hp : ∀ v, 0 ≤ v ⬝ᵥ (A *ᵥ v))
    (ha : 0 < a)
    (h : (A *ᵥ x) ⬝ᵥ (A *ᵥ (A *ᵥ x)) < a*((A *ᵥ x) ⬝ᵥ (A *ᵥ x))) :
    x ⬝ᵥ (A *ᵥ x) < a * (x ⬝ᵥ x) ∧
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) < a^2 * (x ⬝ᵥ x) := by
  have h₁ := hp (A *ᵥ x - a • x)
  have h₂ := dot_self_nonneg (A *ᵥ x - a • x)
  simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,symm_dot hs x (A *ᵥ x),
    dotProduct_comm (A *ᵥ x) x] at h₁ h₂
  have h₃ : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) < a * (x ⬝ᵥ (A *ᵥ x)) := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [h,h₁]
  refine ⟨lt_of_mul_lt_mul_left ?_ ha.le,?_⟩ <;> linarith only [h₂,h₃]

theorem backward_power (hs : Aᵀ = A) (hp : ∀ v, 0 ≤ v ⬝ᵥ (A *ᵥ v))
    (ha : 0 < a)
    (h : (A^m *ᵥ x) ⬝ᵥ (A *ᵥ (A^m *ᵥ x)) < a*((A^m *ᵥ x) ⬝ᵥ (A^m *ᵥ x))) :
    (A^m *ᵥ x) ⬝ᵥ (A^m *ᵥ x) ≤ (a^2)^m * (x ⬝ᵥ x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' A,← mulVec_mulVec] at h ⊢
    obtain ⟨h₁,h₂⟩ := backward hs hp ha h
    rw [pow_succ' (a^2),mul_assoc]
    exact h₂.le.trans (mul_le_mul_of_nonneg_left (ih h₁) (sq_nonneg _))

theorem retained (hs : Aᵀ = A) {u : ι → ℝ} (hu : A *ᵥ u = r • u) (m : ℕ) :
    u ⬝ᵥ (A^m *ᵥ x) = r^m * (u ⬝ᵥ x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' A,← mulVec_mulVec,symm_dot hs,hu,smul_dotProduct,smul_eq_mul,
      ih,pow_succ' r,mul_assoc]

end
end Theory.KitaevCut.Walk
