import InsetStrictGainBounds

/-!
# Quadratic forms and the two last inputs
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Finset Matrix
open Guard (Rows)
noncomputable section

variable {n d : ℕ}

def cost (S : Rows) (x : C n) : ℝ := Defect.value (formAt n S) x x
def update (A : Update n) (x : C (n+2)) : C n := fun k => ∑ i, x i * A i k
def signal (f x : C n) : ℝ := ∑ i, x i * f i

theorem pair_value (f x : C n) :
    (∑ i, ∑ j, x i * (f i * f j) * x j) = (signal f x)^2 := by
  rw [sq,signal,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem gram_nonneg (L : Rows) (x : C n) : 0 ≤ Defect.value (gramAt n L) x x := by
  have he : Defect.value (gramAt n L) x x =
      ∑ k : Fin n, (signal (reading (L k)) x)^2 := by
    simp only [Defect.value,gramAt,Matrix.of_apply,Finset.mul_sum,Finset.sum_mul,← pair_value]
    rw [sum_comm (f := fun k i : Fin n => ∑ j, x i * (reading (L k) i * reading (L k) j) * x j)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [he]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

theorem value_update (S : Rows) (A : Update n) (x : C (n+2)) :
    (∑ i, ∑ j, x i * Defect.value (formAt n S) (A i) (A j) * x j) =
      cost S (update A x) := by
  unfold cost Defect.value update
  simp only [Finset.sum_mul,Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem lift_value (S : Rows) (x : C (n+2)) :
    Defect.value (liftAt n S) x x = cost S (fun i : Fin n => x (Fin.castAdd 2 i)) := by
  unfold Defect.value
  rw [Fin.sum_univ_add]
  simp [liftAt,atCell,real]
  unfold cost Defect.value
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_add]
  simp [formAt,reading,real]

end
end Theory.KitaevCut.Inset.Machine.StrictGain
