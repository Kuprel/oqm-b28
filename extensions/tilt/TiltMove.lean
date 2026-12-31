import TiltIncrement

/-!
# Moving every bond and triple to the start of the chain
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Tilt
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σz)
open Surface Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {m n d : ℕ} {a b l h c r s t u z α β : ℝ}

def report (n : ℕ) (α : ℝ) : Register (n+3) :=
  (((n:ℝ)+3)*(1-α)^2 + ((n:ℝ)+2)*α^2) • (1 : Register (n+3)) +
    (2*α*(1-α)*((n:ℝ)+2)) • (front σz (1 : Register (n+2)) + pairL (n+1)) +
    (2*α^2*((n:ℝ)+1)) • tripleL n

theorem square_herm (n : ℕ) (α : ℝ) : (lineSq n α)ᴴ = lineSq n α := by
  rw [lineSq,conjTranspose_mul,block_herm]

theorem report_zero (α : ℝ) :
    band 0 α + back (lineSq 1 α) 1 = report 0 α := by
  rw [square_two,report,band]
  simp only [back_add,back_smul,back_one,← front_back,pair_left,Nat.cast_zero]
  module

theorem report_step (n : ℕ) (α : ℝ) :
    band (n+1) α + back (report n α) 1 = report (n+1) α := by
  simp only [band,report,back_add,back_smul,back_one,← front_back,pair_left,triple_left,
    Nat.cast_add,Nat.cast_one]
  module

theorem move_square (n : ℕ) (α : ℝ) : Move (lineSq (n+2) α) (report n α) := by
  induction n with
  | zero =>
    rw [step,← report_zero]
    exact (Move.same _).add ((Move.same _).step (square_herm _ _))
  | succ n ih =>
    rw [step,← report_step]
    exact (Move.same _).add (ih.step (square_herm _ _))

end
end Theory.KitaevBlock.Tilt
