import InsetShellStable

/-!
# Same-end Gram vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Theory.KitaevCut.Inset.Machine.Shell
open Ends Guard Matrix Finset KitaevCheck
noncomputable section
variable {n : ℕ} {s : Side}

def Side.vector (s : Side) (n : ℕ) (p : Fin n × Fin n) := s.matrix n p.1 p.2

theorem Side.action (s : Side) (p : Fin n × Fin n) :
    (plain (s.basis n) *ᵥ s.vector n) p =
      (moment n s p.1 p.2:ℝ) / ((s.unit:ℝ)^2 * s.scale) := by
  simp only [plain,matched,tensors,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Side.vector,Side.matrix,Side.basis,of_apply,Matrix.add_apply,moment,total2_cast,
    pairTerm,Int.cast_add,Int.cast_mul,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem Pass.recursion (h : Pass n s) :
    s.vector n = seedPair (s.basis n) + plain (s.basis n) *ᵥ s.vector n := by
  funext p
  have u : 0 < (s.unit:ℝ) := by exact_mod_cast h.unit
  have t : 0 < (s.scale:ℝ) := by exact_mod_cast h.scale
  have test := h.equates p.1 p.2
  simp only [equation,Bool.and_eq_true,decide_eq_true_eq] at test
  rw [Pi.add_apply,s.action,← test.2]
  simp only [seedPair,Basis.seed,Side.basis,Side.vector,
    Side.matrix,of_apply]
  push_cast
  field_simp
  ring

theorem Pass.solution (h : Pass n s) {L : Joint (Fin n) (Fin n)}
    (t : Resolves (plain (s.basis n)) L) :
    L *ᵥ seedPair (s.basis n) = s.vector n := (t.solution h.recursion).symm

end
end Theory.KitaevCut.Inset.Machine.Shell
