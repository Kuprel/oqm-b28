import InsetOddForms

/-!
# Costs of the two children and the charge at the root
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Ends Matrix
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
def form (P : Matrix I I ℝ) (x : I → ℝ) := x ⬝ᵥ (P *ᵥ x)
theorem transport (B : Matrix I J ℝ) (P : Matrix I I ℝ) (x : J → ℝ) :
    form (pull B P) x = form P (B *ᵥ x) := by
  rw [form,form,pull,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec,vecMul_transpose]

def readout (a : Basis I) (x : State I → ℝ) :=
  ∑ i, a.initial i () * x (.inr i)

theorem paid (a : Basis I) (x : State I → ℝ) :
    form (pay a) x = readout a x ^ 2 := by
  simp [form,mulVec,dotProduct,pay,Fintype.sum_sum_type,readout,pow_two,Finset.sum_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable [DecidableEq I]
theorem taxed (x : Local I → ℝ) :
    form (fee I) x = x (.inl (.inl ())) ^ 2 / 16 := by
  simp [form,mulVec,dotProduct,fee,ite_and]
  ring

omit [DecidableEq I] in
theorem pinned (a : Basis I) (x : I → ℝ) :
    form (fence a) x = 4 * (∑ i, a.read () i * x i) ^ 2 := by
  simp only [form,mulVec,dotProduct,fence,of_apply,pow_two,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {a : Basis I} {Y : Matrix I I ℝ} {P : Matrix (State I) (State I) ℝ}

theorem Controls.boundary (g : Controls a Y P) (x : I → ℝ) :
    0 ≤ form P (first Y *ᵥ x) + 4 * (∑ i, a.read () i * x i) ^ 2 := by
  have e := (Matrix.posSemidef_iff_dotProduct_mulVec.mp g.cap).2 x
  rw [star_trivial,lid,add_mulVec,dotProduct_add] at e
  rw [← transport,← pinned]
  exact e

def value (a : Basis I) (P : Matrix (State I) (State I) ℝ) (x : State I → ℝ) :=
  form P x + readout a x ^ 2

theorem Controls.node (g : Controls a Y P) (x : Local I → ℝ) :
    form P (parent a *ᵥ x) + x (.inl (.inl ())) ^ 2 / 16 ≤
      value a P (kid a Y false *ᵥ x) + value a P (kid a Y true *ᵥ x) := by
  have e := (Matrix.posSemidef_iff_dotProduct_mulVec.mp g.split).2 x
  have eq (z : State I → ℝ) : form (P+pay a) z = value a P z := by
    rw [value,← paid,form,add_mulVec,dotProduct_add]; rfl
  rw [star_trivial,balance,sub_mulVec,sub_mulVec,add_mulVec,dotProduct_sub,
    dotProduct_sub,dotProduct_add] at e
  rw [← taxed,← transport,← eq,← eq,← transport,← transport,form,form,form,form]
  linarith only [e]

end
end Theory.KitaevCut.Inset.Machine.Odd
