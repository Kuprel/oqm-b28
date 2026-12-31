import SurfaceRing

/-!
# The three terms added to the open square by one more site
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

def lineSq (n : ℕ) (α : ℝ) : Register (n+1) := block n α * block n α

def band (n : ℕ) (α : ℝ) : Register (n+3) :=
  ((1-α)^2+α^2) • (1 : Register (n+3)) +
    (2*α*(1-α)) • (front σz (1 : Register (n+2)) + pairL (n+1)) +
    (2*α^2) • tripleL n

theorem band_back (n : ℕ) (α : ℝ) : back (band n α) 1 = band (n+1) α := by
  simp only [band,back_add,back_smul,back_one,pair_left,triple_left,← front_back]

theorem expand_front (n : ℕ) (α : ℝ) :
    lineSq (n+1) α = ((1-α)^2+α^2) • (1 : Register (n+2)) +
      (2*α*(1-α)) • pairL n + α • front σz (bracket (block n α) (head n)) +
      front 1 (lineSq n α) := by
  let A := head (n+1)
  let B := front 1 (head n)
  let C := front σz (block n α)
  have bb : B*B = 1 := by rw [show B = front 1 (head n) from rfl,front_mul,head_sq,one_mul,front_one]
  have cc : C*C = front 1 (lineSq n α) := by rw [show C = front σz (block n α) from rfl,front_mul,sz_sq]; rfl
  have cb : bracket C B = front σz (bracket (block n α) (head n)) := by
    simp only [B,C,bracket,front_mul,mul_one,one_mul,front_add]
  have eq : lineSq (n+1) α =
      (1-α)^2 • (A*A) + α^2 • (B*B) + C*C +
      (α*(1-α)) • bracket B A + (1-α) • bracket A C + α • bracket C B := by
    rw [lineSq,block_front]
    simp only [A,B,C,bracket,mul_add,add_mul,smul_mul_assoc,mul_smul_comm]
    module
  rw [eq,bb,cc,cb,show A*A = 1 from head_sq _,show bracket B A = _ from head_pair n,
    show bracket A C = 0 from head_anti _]
  module

theorem square_two (α : ℝ) :
    lineSq 1 α = (2*(1-α)^2+α^2) • (1 : Register 2) +
      (2*α*(1-α)) • (front σz (1 : Register 1) + pairL 0) := by
  rw [expand_front,lineSq,block_zero,bracket_scale,bracket,head_sq,smul_mul_assoc,
    mul_smul_comm,head_sq]
  simp only [front_smul,front_add,front_one]
  module

theorem step (n : ℕ) (α : ℝ) :
    lineSq (n+2) α = band n α + front 1 (lineSq (n+1) α) := by
  rw [expand_front,head_bracket,front_add,front_smul,front_smul,band,tripleL]
  module

end
end Theory.KitaevBlock.Tilt
