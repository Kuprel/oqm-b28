import ClosureCancel

/-!
# Two cancellations for the local terms at the cut

A linear Majorana and its nearest cubic neighbor provide the tests.
Their translated terms can be placed separately at either end.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Closure
open Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


def zL (n : ℕ) := front σz (1 : Register n)
def zLast (n : ℕ) := back (1 : Register n) σz
def zR (n : ℕ) := back (zLast (n+1)) 1

theorem reverse_move {X Y : Register (n+1)} (h : Move X Y) : Move Y X := by
  obtain ⟨B,hB,k⟩ := h
  refine ⟨-B,by rw [conjTranspose_neg,hB],?_⟩
  rw [back_neg,front_neg,neg_sub_neg,← neg_sub,k,neg_sub]

theorem z_move (n : ℕ) : Move (zLast n) (zL n) := by
  induction n with
  | zero =>
    rw [zLast,zL,first_last]
    exact Move.same _
  | succ n ih =>
    have b := ih.step (by rw [zLast,back_star,conjTranspose_one,sz_herm])
    simpa only [zLast,zL,front_back 1 σz,← front_back σz 1,front_one,back_one] using b

theorem shift_z (n : ℕ) : Move (front σz (1 : Register (n+4))) (inside (zR n)) := by
  refine (move_z n).trans (reverse_move ?_)
  have h := (z_move (n+1)).right.right.left
  simpa only [zR,zL,inside,← front_back,back_one] using h

theorem shift_triple (n : ℕ) :
    Move (front σz (back (pairL (n+1)) 1)) (inside (tripleR n)) := by
  apply Move.trans (Y := inside (tripleL n)) _ (reverse_move (triple_move n).right.left)
  let D := back (tripleL n) 1
  refine ⟨D,by simp only [D,tripleL,pairL,head,back_star,front_star,sz_herm,sx_herm,
    conjTranspose_one],?_⟩
  rw [inside,tripleL,pair_left]
  simp only [D,tripleL,front_back]

theorem linear_cancel (n : ℕ) (α : ℝ) :
    Cancel α ((1-α) • (1 : Register (n+3)) + α • pairL (n+1) + α • zR n) := by
  have m := (((Move.same (1 : Register (n+5))).scale (1-α)).add
    ((Move.same (inside (pairL (n+1)))).scale α)).add ((shift_z n).scale α)
  apply cancel_of_move (pad_ok (head_star (n+2)) (odd_head _)) _
    (by simpa only [inside,front_add,back_add,front_smul,back_smul,front_one,back_one] using m)
  have h : bracket (prior (n+2)) (head (n+2)) = 0 := by
    rw [prior_front,bracket_swap,head_anti]
  have z : back (0 : Register (n+3)) σx = 0 := by ext; simp [back_apply]
  rw [pad_bracket (odd_head _),h,z,head_bracket,
    show bracket (head (n+2)) (head (n+2)) = (2:ℝ) • (1 : Register (n+3)) by
      rw [bracket,head_sq,two_smul]]
  have f : front 1 (0 : Register (n+4)) = 0 := by ext; simp [front_apply]
  simp only [inside,back_add,front_add,back_smul,front_smul,back_one,front_one,f]
  module

theorem cubic_odd (n : ℕ) : Surface.Odd (front 1 (head n)) := by
  have h := odd_head n
  unfold Surface.Odd at h ⊢
  rw [parity_front,front_mul,front_mul,mul_one,one_mul,h,front_neg]

theorem cubic_cancel (n : ℕ) (α : ℝ) :
    Cancel α (α • (1 : Register (n+3)) + (1-α) • zL (n+2) +
      (1-α) • pairR (n+1) + α • tripleL n + α • tripleR n) := by
  have m := (((((Move.same (1 : Register (n+5))).scale α).add
    ((Move.same (inside (zL (n+2)))).scale (1-α))).add
    ((reverse_move (pair_move (n+1)).right.left).scale (1-α))).add
    ((Move.same (inside (tripleL n))).scale α)).add ((shift_triple n).scale α)
  apply cancel_of_move (pad_ok (by rw [front_star,conjTranspose_one,head_star])
    (cubic_odd (n+1))) _
    (by simpa only [inside,front_add,back_add,front_smul,back_smul,front_one,back_one] using m)
  have h : bracket (prior (n+2)) (front 1 (head (n+1))) = 0 := by
    rw [prior_front]
    have g : bracket (prior (n+1)) (head (n+1)) = 0 := by
      rw [prior_front,bracket_swap,head_anti]
    have z : front σz (0 : Register (n+2)) = 0 := by ext; simp [front_apply]
    rw [bracket,front_mul,front_mul,one_mul,mul_one,← front_add,← bracket,g,z]
  have z : back (0 : Register (n+3)) σx = 0 := by ext; simp [back_apply]
  have f : front 1 (0 : Register (n+4)) = 0 := by ext; simp [front_apply]
  rw [pad_bracket (cubic_odd _),h,z,f,bracket_swap (head _),head_pair,near_term]
  simp only [inside,zL,back_add,front_add,back_smul,front_smul,back_one,front_one]
  module

end
end Theory.KitaevBlock.Closure
