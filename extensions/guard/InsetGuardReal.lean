import InsetGuardTests

/-!
# Scaling the integer inequalities

The denominator of the transition product is 2^(84+20).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.Inset.Machine.Guard
open Finset Matrix
noncomputable section

variable {s : Dyadic.Data} {n : ℕ} {V : Proposal}

def scale (n : ℕ) (f : ℕ → ℕ → ℤ) (d : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => (f i k : ℝ) / 2^d

def base (n : ℕ) (L : Rows) := scale n (fun i => elem (L i)) 20

def image (s : Dyadic.Data) (n : ℕ) (L : Rows) := scale n (prod s n L) 104

def innerRow (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  ∑ k, X i k * X j k

theorem scaled (f : ℕ → ℕ → ℤ) (d : ℕ) (i j : Fin n) :
    innerRow (scale n f d) i j = (intGram n f i j : ℝ) / 2^(d+d) := by
  rw [intGram,← Fin.sum_univ_eq_sum_range]
  simp only [innerRow,scale,Matrix.of_apply,Int.cast_sum,Int.cast_mul,Finset.sum_div,
    div_mul_div_comm,← pow_add]

theorem real_difference (s : Dyadic.Data) (L : Rows) (i j : Fin n) :
    (1.0125:ℝ)^2 * innerRow (image s n L) i j - innerRow (base n L) i j +
      (if i = j then 1 else 0) =
    -(difference s n L i j : ℝ) / (80^2 * 2^208) := by
  rw [base,image,scaled,scaled,difference]
  have u : (if i.val = j.val then (2:ℤ)^40 else 0) =
      (if i = j then (2:ℤ)^40 else 0) := by simp only [Fin.val_inj]
  rw [u]
  split <;> push_cast <;> norm_num <;> ring

theorem compare_int (x : ℤ) (c : ℕ) (hc : 0 < c) (hp : 0 < n)
    (h : x.natAbs * (2*n) ≤ c) :
    |-(x : ℝ) / c| ≤ (1:ℝ)/(2*n) := by
  have h₀ : (0:ℝ) < c := by positivity
  rw [abs_div,abs_neg,abs_of_pos h₀,div_le_div_iff₀ h₀ (by positivity),one_mul]
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast h

theorem Accepted.real_gram (h : Accepted s n V) (i j : Fin n)
    (same : s.odd i = s.odd j) :
    |(1.0125:ℝ)^2 * innerRow (image s n V.fwd) i j - innerRow (base n V.fwd) i j +
      (if i = j then 1 else 0)| ≤ 1/(2*(n:ℝ)) := by
  rw [real_difference]
  have t := compare_int _ _ (by positivity) h.positive (h.gram i.isLt j.isLt same)
  push_cast at t
  norm_num at t ⊢
  exact t

end
end Theory.KitaevCut.Inset.Machine.Guard
