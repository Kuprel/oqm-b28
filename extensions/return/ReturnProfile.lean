import ReturnLower

/-!
# Ratios of the return coefficients to the binomial coefficients
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Return
open Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}


open InverseMoment Polynomial

def profile (n m i : ℕ) : ℝ := ((returns n m).coeff i : ℝ) / ((reference n m).coeff i : ℝ)

theorem binomial (n m i : ℕ) :
    (reference n m).coeff i =
      ((n:ℤ)+1)^(2*m) * (3^(4*m-i)*((4*m).choose i:ℤ)) := by
  have h : reference n m =
      Polynomial.C (((n:ℤ)+1)^(2*m)) * (Polynomial.X+Polynomial.C (3:ℤ))^(4*m) := by
    rw [reference,mul_pow,← pow_mul,show 2*(2*m)=4*m by ring,add_comm (3:Polynomial ℤ)]
    simp
  rw [h,coeff_C_mul,coeff_X_add_C_pow]

theorem reference_pos (n m i : ℕ) (hi : i ≤ 4*m) :
    0 < ((reference n m).coeff i : ℝ) := by
  rw [binomial]
  have h := Nat.choose_pos hi
  positivity

theorem range_profile (n m i : ℕ) (hi : i ≤ 2*m) :
    profile n m i ∈ Ioc (0:ℝ) 1 := by
  have h := reference_pos n m i (by omega)
  rw [profile]
  exact ⟨div_pos (by exact_mod_cast positive_coeff n m i hi) h,
    (div_le_one h).mpr (by exact_mod_cast (bounded n m i).2)⟩

theorem profile_start (n : ℕ) (hm : 0 < m) :
    profile n m 0 = 1 ∧ profile n m 1 = 1 := by
  constructor
  · rw [profile,first_two _ _ _ (by decide)]
    exact div_self (reference_pos n m 0 (by omega)).ne'
  · rw [profile,first_two _ _ _ (by decide)]
    exact div_self (reference_pos n m 1 (by omega)).ne'

theorem profile_end (n m i : ℕ) (hi : 2*m < i) : profile n m i = 0 := by
  rw [profile,coeff_eq_zero_of_natDegree_lt ((degree_returns n m).trans_lt hi)]
  simp

theorem witness_coeff (n i : ℕ) :
    (witness n).coeff i = (reference n (n*n)).coeff i - 4^n * (returns n (n*n)).coeff i := by
  have he : (4:Polynomial ℤ)^n = Polynomial.C (4^n:ℤ) := by simp
  rw [witness,coeff_sub,he,coeff_C_mul]

theorem profile_order (n i : ℕ) (hi : i ≤ 4*(n*n)) :
    0 ≤ (witness n).coeff i ↔ profile n (n*n) i ≤ 1/(4:ℝ)^n := by
  rw [witness_coeff,sub_nonneg,profile,div_le_div_iff₀ (reference_pos n _ i hi) (by positivity),
    one_mul,mul_comm _ ((4:ℝ)^n)]
  exact_mod_cast Iff.rfl

end
end Theory.KitaevCut.Return
