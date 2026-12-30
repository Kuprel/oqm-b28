import Kitaev.Witness
import Kitaev.SpinEstimate

/-!
# Moving a local observable between the two ends of a block

The difference of a term and its translate is a boundary correction of
the form allowed by the local witness test.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevBlock.Surface
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ}

def Move (X Y : Register (n+1)) : Prop :=
  ∃ B : Register n, Bᴴ = B ∧ X-Y = back B 1 - front 1 B

variable {X Y W V : Register (n+1)}

theorem Move.same (X : Register (n+1)) : Move X X := by
  refine ⟨0,conjTranspose_zero,?_⟩
  ext
  simp [front_apply,back_apply]

theorem Move.add (h : Move X Y) (g : Move W V) : Move (X+W) (Y+V) := by
  obtain ⟨B,hB,t⟩ := h
  obtain ⟨C,hC,s⟩ := g
  refine ⟨B+C, by rw [conjTranspose_add,hB,hC],?_⟩
  rw [back_add,front_add,add_sub_add_comm,t,s]
  abel

theorem Move.scale (h : Move X Y) (r : ℝ) : Move (r • X) (r • Y) := by
  obtain ⟨B,hB,t⟩ := h
  refine ⟨r • B,by rw [conjTranspose_smul,star_trivial,hB],?_⟩
  rw [← smul_sub,t,back_smul,front_smul,smul_sub]

theorem Move.trans (h : Move X Y) (g : Move Y V) : Move X V := by
  obtain ⟨B,hB,t⟩ := h
  obtain ⟨C,hC,s⟩ := g
  refine ⟨B+C,by rw [conjTranspose_add,hB,hC],?_⟩
  rw [back_add,front_add,add_sub_add_comm,← t,← s]
  abel

theorem Move.right (h : Move X Y) : Move (back X 1) (back Y 1) := by
  obtain ⟨B,hB,t⟩ := h
  refine ⟨back B 1,by rw [back_star,hB,conjTranspose_one],?_⟩
  rw [← back_sub,t,back_sub,front_back]

theorem Move.left (h : Move X Y) : Move (front 1 X) (front 1 Y) := by
  obtain ⟨B,hB,t⟩ := h
  refine ⟨front 1 B,by rw [front_star,hB,conjTranspose_one],?_⟩
  rw [← front_sub,t,front_sub,front_back]

theorem Move.step (h : Move X Y) (hx : Xᴴ = X) :
    Move (front 1 X) (back Y 1) := by
  apply Move.trans (Y := back X 1) _ h.right
  refine ⟨-X,by rw [conjTranspose_neg,hx],?_⟩
  rw [back_neg,front_neg]
  abel

def pairL (n : ℕ) := front σx (head n)
def pairR (n : ℕ) := back (back (1 : Register n) σx) σx

def tripleL (n : ℕ) := front σz (pairL n)
def tripleR (n : ℕ) := back (back (back (1 : Register n) σz) σx) σx

theorem first_last (U : BitMat) :
    back (1 : Register 0) U = front U (1 : Register 0) := by
  have m (i j : Bits 0) : (1 : Register 0) i j = 1 := by
    rw [show i = j by funext k; exact Fin.elim0 k,one_apply_eq]
  ext x y
  rw [front_apply,back_apply,m,m,one_mul,mul_one]; rfl

theorem pair_left (n : ℕ) : pairL (n+1) = back (pairL n) 1 := by
  rw [pairL,pairL,head_back,front_back]

theorem pair_right (n : ℕ) : pairR (n+1) = front 1 (pairR n) := by
  rw [pairR,pairR,front_back,front_back,front_one]

theorem triple_left (n : ℕ) : tripleL (n+1) = back (tripleL n) 1 := by
  rw [tripleL,tripleL,pair_left,front_back]

theorem triple_right (n : ℕ) : tripleR (n+1) = front 1 (tripleR n) := by
  rw [tripleR,tripleR,front_back,front_back,front_back,front_one]

theorem pair_move (n : ℕ) : Move (pairR n) (pairL n) := by
  induction n with
  | zero =>
    rw [pairL,pairR,head,← first_last,front_back,first_last]
    exact Move.same _
  | succ n ih =>
    rw [pair_left,pair_right]
    exact ih.step (by simp only [pairR,back_star,sx_herm,conjTranspose_one])

theorem triple_move (n : ℕ) : Move (tripleR n) (tripleL n) := by
  induction n with
  | zero =>
    have m : pairR 0 = pairL 0 := by
      rw [pairL,pairR,head,← first_last,front_back,first_last]
    rw [tripleL,← m,tripleR,pairR,front_back,front_back,first_last]
    exact Move.same _
  | succ n ih =>
    rw [triple_left,triple_right]
    exact ih.step (by simp only [tripleR,back_star,sz_herm,sx_herm,conjTranspose_one])

end
end Theory.KitaevBlock.Surface
