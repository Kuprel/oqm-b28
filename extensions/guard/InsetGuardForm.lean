import InsetGuardParity

/-!
# The factor defines a genuine inner product

The shifted estimate already implies injectivity. In particular the
argument requires neither a Cholesky hypothesis nor a claimed rank.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Guard
open Matrix Defect
noncomputable section

abbrev Coord (n : ℕ) := Fin n → ℝ
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

def standard (n : ℕ) := Pi.basisFun ℝ (Fin n)
def coordinates (n : ℕ) : Space n ≃ₗ[ℝ] Coord n :=
  (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv

def factor (X : Square n) : Coord n →ₗ[ℝ] Space n :=
  (coordinates n).symm.toLinearMap.comp X.vecMulLinear

theorem act (X : Square n) (x : Coord n) : factor X x = (coordinates n).symm (x ᵥ* X) :=
  rfl

theorem act_mul (A X : Square n) (x : Coord n) :
    factor (A * X) x = factor X (x ᵥ* A) := by
  rw [act, act, Matrix.vecMul_vecMul]

theorem act_basis (X : Square n) (i : Fin n) :
    factor X (standard n i) = (coordinates n).symm (X.row i) := by
  rw [act,standard,Pi.basisFun_apply,Matrix.single_vecMul,one_smul]

def energy (X : Square n) : LinearMap.BilinForm ℝ (Coord n) :=
  LinearMap.BilinForm.comp (innerₗ (Space n)) (factor X) (factor X)

theorem energy_diag (X : Square n) (x : Coord n) : energy X x x = ‖factor X x‖^2 :=
  real_inner_self_eq_norm_sq (factor X x)

theorem energy_entry (X : Square n) (i j : Fin n) :
    energy X (standard n i) (standard n j) = innerRow X i j := by
  change inner ℝ (factor X (standard n i)) (factor X (standard n j)) = _
  rw [act_basis,act_basis,PiLp.inner_apply]
  simp only [Real.inner_apply]
  rfl

def balance (s : Dyadic.Data) (X : Square n) : LinearMap.BilinForm ℝ (Coord n) :=
  (1.0125:ℝ)^2 • (energy (s.trans n false * X) + energy (s.trans n true * X)) - energy X

variable {s : Dyadic.Data} {V : Proposal}

theorem Accepted.test (h : Accepted s n V) (i j : Fin n) :
    |entries (standard n) (balance s (base n V.fwd)) i j + (if i = j then 1 else 0)| ≤
      (1:ℝ)/(2*Fintype.card (Fin n)) := by
  simp only [entries,Matrix.of_apply,balance,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,energy_entry,Fintype.card_fin]
  exact h.shift i j

theorem Accepted.lower (h : Accepted s n V) (x : Coord n) :
    (1/2:ℝ) * ∑ i, (x i)^2 ≤ ‖factor (base n V.fwd) x‖^2 := by
  have aux := unit_shift (D := entries (standard n) (balance s (base n V.fwd)))
    h.test ((standard n).equivFun x)
  rw [entries_value] at aux
  simp only [standard,Pi.basisFun_equivFun,LinearEquiv.refl_apply,balance,LinearMap.sub_apply,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,energy_diag] at aux
  linarith only [aux,sq_nonneg ‖factor (s.trans n false * base n V.fwd) x‖,
    sq_nonneg ‖factor (s.trans n true * base n V.fwd) x‖]

theorem Accepted.injective (h : Accepted s n V) : Function.Injective (factor (base n V.fwd)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have t := h.lower x
  rw [hx,norm_zero] at t
  have z : ∑ i, (x i)^2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at z
  ext i
  simpa using z i (Finset.mem_univ _)

def Accepted.equivalence (h : Accepted s n V) : Coord n ≃ₗ[ℝ] Space n :=
  LinearEquiv.ofBijective _ ⟨h.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (coordinates n).symm.finrank_eq).mp h.injective⟩

def Accepted.basis (h : Accepted s n V) : Module.Basis (Fin n) ℝ (Space n) :=
  Module.Basis.ofEquivFun h.equivalence.symm

end
end Theory.KitaevCut.Inset.Machine.Guard
