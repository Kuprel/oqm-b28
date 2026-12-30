import InsetStrictZeroMetric

/-!
# Transposing the zero-run bound

A column residual pairs with a solution for a row. This gives a
coordinate estimate without another matrix norm certificate.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.StrictRun
open Guard Finset Matrix
noncomputable section

variable {s : Dyadic.Data} {n : ℕ} {V : Proposal}

def rowOp (s : Dyadic.Data) (n : ℕ) : Coord n →ₗ[ℝ] Coord n :=
  LinearMap.id - (s.trans n false).vecMulLinear

theorem row_apply (s : Dyadic.Data) (n : ℕ) (x : Coord n) :
    rowOp s n x = x - x ᵥ* s.trans n false := rfl

def colOp (s : Dyadic.Data) (n : ℕ) (y : Coord n) : Coord n :=
  y - s.trans n false *ᵥ y

theorem duality (s : Dyadic.Data) (x y : Coord n) :
    rowOp s n x ⬝ᵥ y = x ⬝ᵥ colOp s n y := by
  rw [row_apply,colOp,sub_dotProduct,dotProduct_sub,dotProduct_mulVec]

theorem row_onto (h : Accepted s n V) : Function.Surjective (rowOp s n) := by
  rw [← LinearMap.injective_iff_surjective,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  ext i
  have t := inverse_bd h (x := x) (C := 0) le_rfl (fun j => by
    rw [← row_apply,hx]
    simp) i
  simpa using t

theorem pairing {x y : Coord n} {u v : ℝ} (hu : 0 ≤ u)
    (hx : ∀ i, |x i| ≤ u) (hy : ∀ i, |y i| ≤ v) :
    |x ⬝ᵥ y| ≤ n * (u * v) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin n) : |x i * y i| ≤ u * v := by
    rw [abs_mul]
    exact mul_le_mul (hx i) (hy i) (abs_nonneg _) hu
  simpa only [Fintype.card_fin] using sum_bound h

theorem column_bd (h : Accepted s n V) {y : Coord n} {C : ℝ}
    (hc : 0 ≤ C) (hy : ∀ i, |colOp s n y i| ≤ C) (i : Fin n) :
    |y i| ≤ 1391569403904*C := by
  obtain ⟨x,hx⟩ := row_onto h (standard n i)
  have u (j : Fin n) : |(x - x ᵥ* s.trans n false) j| ≤ 1 := by
    rw [← row_apply,hx,standard,Pi.basisFun_apply]
    by_cases e : j=i <;> simp [e]
  have b := pairing (by norm_num : (0:ℝ) ≤ 679477248*1)
    (inverse_bd h (by norm_num) u) hy
  rw [← duality,hx,standard,Pi.basisFun_apply] at b
  have p : Pi.single i (1:ℝ) ⬝ᵥ y = y i := by simp [dotProduct,Pi.single_apply,ite_mul]
  rw [p] at b
  have hn : (n:ℝ) ≤ 2048 := by exact_mod_cast h.size
  linarith only [b,mul_le_mul_of_nonneg_right hn hc,hc]

end
end Theory.KitaevCut.Inset.Machine.StrictRun
