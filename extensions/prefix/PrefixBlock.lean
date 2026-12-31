import TurnBounds

/-!
# Signed block extension and the first spin
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Prefix
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Sq (ι : Type) := Matrix ι ι ℝ

omit [Fintype ι] [DecidableEq ι] in
def lift (A : Sq ι) : Sq (ι ⊕ ι) := fromBlocks A 0 0 (-A)

omit [Fintype ι] [DecidableEq ι] in
def low (A : Sq ι) : Sq (ι ⊕ ι) := fromBlocks 0 0 0 A

def Opp (A B : Sq ι) := A * B + B * A = 0

variable {A B C : Sq ι}

theorem Opp.flip (h : Opp A B) : Opp B A := (add_comm _ _).trans h

theorem Opp.plus (h : Opp A C) (k : Opp B C) : Opp (A+B) C := by
  unfold Opp at *
  rw [add_mul,mul_add,add_add_add_comm,h,k,add_zero]

theorem Opp.minus (h : Opp A C) (k : Opp B C) : Opp (A-B) C := by
  unfold Opp at *
  rw [sub_mul,mul_sub,sub_add_sub_comm,h,k,sub_zero]

theorem Opp.scale (h : Opp A C) (t : ℝ) : Opp (t • A) C := by
  unfold Opp at *
  rw [smul_mul_assoc,mul_smul_comm,← smul_add,h,smul_zero]

theorem Opp.extend (h : Opp A B) : Opp (lift A) (lift B) := by
  unfold Opp at *
  simp only [lift,fromBlocks_multiply,neg_mul_neg,mul_zero,zero_mul,zero_add,add_zero]
  rw [fromBlocks_add,h]
  simp

theorem Opp.lower (h : Opp A B) : Opp (low A) (lift B) := by
  unfold Opp at *
  simp only [lift,low,fromBlocks_multiply,mul_neg,neg_mul,mul_zero,zero_mul,zero_add,add_zero]
  rw [fromBlocks_add,← neg_add,h]
  simp

theorem head_opp (A : Sq ι) : Opp (fromBlocks 0 1 1 0) (lift A) := by
  unfold Opp
  simp [lift,fromBlocks_multiply,fromBlocks_add]

theorem lift_symm (h : Aᵀ = A) : (lift A)ᵀ = lift A := by
  simp only [lift,fromBlocks_transpose,transpose_zero,transpose_neg,h]

theorem low_symm (h : Aᵀ = A) : (low A)ᵀ = low A := by
  simp only [low,fromBlocks_transpose,transpose_zero,h]

theorem lift_sq (h : A*A = 1) : lift A * lift A = 1 := by
  simp [lift,fromBlocks_multiply,h]

theorem lift_sub (A B : Sq ι) : lift A - lift B = lift (A-B) := by
  ext (i|i) (j|j) <;> simp [lift]
  ring

theorem lift_add (A B : Sq ι) : lift (A+B) = lift A + lift B := by
  ext (i|i) (j|j) <;> simp [lift]
  ring

theorem lift_zero : lift (0 : Sq ι) = 0 := by simp [lift]

theorem split_extension (t : ℝ) (A B : Sq ι) :
    P t 1 A B = t • (fromBlocks 0 1 1 0) + lift A - (2:ℝ) • low B := by
  ext (i|i) (j|j) <;> simp [P,lift,low]

def up (A : Mat n) : Mat (n+1) := lift A
def edge (A : Mat n) : Mat (n+1) := low A

theorem top_opp (A : Mat n) : Opp (T (n+1)) (up A) := head_opp A

theorem decompose (n : ℕ) (t : ℝ) : D t (n+1) =
    t • T (n+1) + up (D t n) - (2:ℝ) • edge (T n) :=
  split_extension t (D t n) (T n)

end
end Theory.KitaevCut.Prefix
