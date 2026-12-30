import SpliceCriterion

/-!
# Finite powers of the adjugate

After rescaling, a single sum of squares bounds the inverse ground
energy from both sides. All expressions can be evaluated without division.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.InverseMoment
open Splice Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
variable {a b x y z k p : ℝ}

theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  induction n with
  | zero => change Fintype.card Unit = 2^0; simp
  | succ n ih =>
    change Fintype.card (Cube n ⊕ Cube n) = _
    rw [Fintype.card_sum,ih,pow_succ,mul_two]

theorem regular (ht : 0 < t) (n : ℕ) : (arm t n).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  have hs := ht.trans_le (signed_lower ht hu)
  have hvv := lt_of_le_of_ne (dot_self_nonneg v) (Ne.symm (mt dot_self_eq_zero' hv))
  have hh := hu.least v
  rw [q,hv',zero_dotProduct] at hh
  exact (not_lt.mpr hh) (mul_pos (by positivity) hvv)

theorem projection {u : Cube n → ℝ} (hu : u ⬝ᵥ u = 1) (v : Cube n → ℝ) :
    (u ⬝ᵥ v)^2 ≤ v ⬝ᵥ v := by
  have hh := dot_self_nonneg (v-(u ⬝ᵥ v) • u)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,hu,dotProduct_comm v u] at hh
  linarith only [hh]

variable {A : Mat n} {u : Cube n → ℝ}

theorem proj_power (ha : Aᵀ = A) (hu : Good A u s) (v : Cube n → ℝ) (m : ℕ) :
    s^m * (u ⬝ᵥ (A.adjugate ^ m *ᵥ v)) = A.det^m * (u ⬝ᵥ v) := by
  induction m with
  | zero => rw [pow_zero,pow_zero,pow_zero,one_mulVec]
  | succ m ih =>
    have hh := symm_dot ha u (A.adjugate *ᵥ (A.adjugate ^ m *ᵥ v))
    rw [hu.eig,smul_dotProduct,smul_eq_mul,mulVec_mulVec,mul_adjugate,
      smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul] at hh
    rw [pow_succ,pow_succ' A.adjugate,pow_succ,← mulVec_mulVec,mul_assoc,← hh]
    linear_combination A.det * ih

theorem upper_power (hu : Good A u s) (v : Cube n → ℝ) (m : ℕ) :
    (s^2)^m * q (A.adjugate ^ m) v ≤ (A.det^2)^m * (v ⬝ᵥ v) := by
  induction m with
  | zero => simp [q]
  | succ m ih =>
    have h := hu.least (A.adjugate ^ (m+1) *ᵥ v)
    rw [q,pow_succ' A.adjugate,← mulVec_mulVec,mulVec_mulVec (A.adjugate ^ m *ᵥ v),
      mul_adjugate,smul_mulVec,smul_dotProduct,dotProduct_smul,one_mulVec,
      smul_eq_mul,smul_eq_mul] at h
    rw [pow_succ, pow_succ (A.det^2),q,pow_succ' A.adjugate,← mulVec_mulVec]
    unfold q at ih
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (s^2)^m by positivity)
    have ii := mul_le_mul_of_nonneg_left ih (sq_nonneg A.det)
    linarith only [hh,ii]

theorem lower_power (ha : Aᵀ = A) (hu : Good A u s) (v : Cube n → ℝ) (m : ℕ) :
    (A.det^2)^m * (u ⬝ᵥ v)^2 ≤ (s^2)^m * q (A.adjugate ^ m) v := by
  rw [← pow_mul,mul_comm 2 m,pow_mul,← mul_pow,← proj_power ha hu v m,mul_pow,
    ← pow_mul,mul_comm m 2,pow_mul]
  exact mul_le_mul_of_nonneg_left (projection hu.unit _) (by positivity)

end
end Theory.KitaevCut.InverseMoment
