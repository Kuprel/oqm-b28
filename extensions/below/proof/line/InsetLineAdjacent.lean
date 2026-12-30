import InsetLineBranches

/-!
# The two children at an empty middle

Flipping the first bit of the suffix amounts to inserting one bit
and reading the transition of its complement.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
    {n : ℕ} {u : Series} {e : ℝ}

theorem toggle_pair (q : Series) :
    toggle q = letter [false] ⋆ᵣ tailAt true q + letter [true] ⋆ᵣ tailAt false q := by
  simp only [letter,put_mul,empty_mul]
  funext w
  cases w with
  | nil => simp [toggle,put]
  | cons c w => cases c <;> simp [toggle,put,tailAt]

theorem toggle_root (hu : Stops n u) (p q : Series) :
    middleOf p (toggle q) u [] =
      middleOf p (tailAt true q) u [false] + middleOf p (tailAt false q) u [true] := by
  rw [middle_root hu,toggle_pair,Inset.mul_add,map_add,middle_read hu,middle_read hu]

namespace SideData
variable {s : SideData I K H} (b : Basis J)

def strip (s : SideData I K H) := s.route.low - s.base.trans false * s.route.ap false

variable [DecidableEq I] [DecidableEq K]
theorem Good.strip_at (h : s.Good true e) :
    push s.strip (s.full.col true) = fun i => highEnd (s.base.col true i) := by
  apply of_push
  intro w
  rw [strip,sub_mulVec,← mulVec_mulVec,(h.fits w).low,(h.fits w).ap false]
  change vec (s.base.col true) w - masked s.base w = _
  exact (mask_at s.base w).symm

def touch (s : SideData I K H) (b : Basis J) (X : Bool → Matrix H J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j => s.base.tag i * ((s.strip * X false * (b.trans true)ᵀ) i j +
    (s.strip * X true * (b.trans false)ᵀ) i j)

theorem Good.child (h : s.Good true e) (hu : Stops n u) (i : I) (j : J) (d c : Bool) :
    middleOf (highEnd (s.base.col true i)) (tailAt c (b.col false j)) u [d] =
      (s.strip * cut s.full b u [d] * (b.trans c)ᵀ) i j := by
  have ht : (fun j => tailAt c (b.col false j)) = push (b.trans c) (b.col false) :=
    funext fun j => b.col_bit j c
  change moment (fun i => highEnd (s.base.col true i))
    (fun j => tailAt c (b.col false j)) u [d] i j = _
  rw [ht,← h.strip_at,last_push hu,left_push hu]
  rfl

theorem Good.touch_at (h : s.Good true e) (hu : Stops n u) (ha : s.base.Valid)
    (i : I) (j : J) :
    middleOf (highEnd (grade (s.base.col true i))) (toggle (b.col false j)) u [] =
      s.touch b (fun d => cut s.full b u [d]) i j := by
  rw [show grade (s.base.col true i) = _ from ha.pure true _,high_smul,
    ← left_read hu,map_smul,smul_eq_mul,left_read hu,toggle_root hu,h.child b hu,h.child b hu]
  rfl

theorem Good.adj (h : s.Good true e) (hu : Stops n u) (ha : s.base.Valid) (D : Joint I J) :
    weigh D (adjacent s.base b u) =
      2 * innerM (effect D (cut s.base b u [])) (s.touch b (fun d => cut s.full b u [d])) := by
  rw [← weigh_pair,← weigh_mul]
  apply congrArg (weigh D)
  funext i k
  rw [adjacent,segment_closed,h.touch_at b hu ha]
  rfl

end SideData
end
end Theory.KitaevCut.Inset.Ends.Line
