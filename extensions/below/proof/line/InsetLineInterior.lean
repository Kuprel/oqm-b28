import InsetLineAcross

/-!
# The one-sided symbol before the adjacent-bit terms

The two moving contributions become one matrix on the enlarged list.
When the input has an empty middle only the first contribution remains.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
    [DecidableEq I] [DecidableEq K] {n : ℕ} {u : Series} {e : ℝ} {left : Bool}

namespace SideData
variable {s : SideData I K H} (b : Basis J)

theorem Good.base_at (h : s.Good left e) (hu : Stops n u) (w : Word) :
    cut s.base b u w = s.route.low * cut s.full b u w := by
  have hp := of_push _ _ _ (fun w => (h.fits w).low)
  exact (congrArg (fun p => moment p (b.col false) u w) hp.symm).trans (left_push hu _ _ _ _)

theorem Good.front_at (h : s.Good left e) (hu : Stops n u) (w : Word) :
    moment (short s.base s.aux s.T left e) (b.col false) u w =
    s.route.front * cut s.full b u w := by
  have hp := of_push _ _ _ (fun w => (h.fits w).front)
  rw [← hp,left_push hu]
  rfl

theorem Good.rear_at (h : s.Good left e) (hu : Stops n u) (w : Word) :
    moment (extra s.base s.aux s.Y) (b.col false) u w =
    s.route.rear * cut s.full b u w := by
  have hp := of_push _ _ _ (fun w => (h.fits w).rear)
  rw [← hp,left_push hu]
  rfl

theorem Good.ap_at (h : s.Good left e) (hu : Stops n u) (w : Word) (d : Bool) :
    moment (ext s.base d) (b.col false) u w = s.route.ap d * cut s.full b u w := by
  have hp := of_push _ _ _ (fun w => (h.fits w).ap d)
  rw [← hp,left_push hu]
  rfl

theorem Good.rim_at (h : s.Good left e) (hu : Stops n u) (w : Word)
    (d : Bool) (hd : left ∨ d) :
    moment (rim s.base left d) (b.col false) u w = s.route.edge d * cut s.full b u w := by
  have hp := of_push _ _ _ (fun w => (h.fits w).edge d hd)
  rw [← hp,left_push hu]
  rfl

def interior (s : SideData I K H) :=
  s.route.frontᵀ * s.Y * s.route.low + s.route.lowᵀ * s.T * (s.route.rear - s.coeff * s.route.low)

def forward (s : SideData I K H) (left : Bool) (e : ℝ) (z : Bool) (u : Series)
    (i k : I × J) :=
  segment z (s.base.col true k.1) (b.col false k.2)
    (short s.base s.aux s.T left e i.1) (b.col false i.2) u u

theorem Good.forward_eq (h : s.Good left e) (hu : Stops n u) (D : Joint I J) (z : Bool) :
    weigh D (forward b s left e z u) = useAt n z (fun w =>
      innerM (effect D (cut s.base b u w)) (s.route.front * cut s.full b u w)) := by
  unfold forward
  rw [weigh_segment hu]
  simp only [h.front_at b hu]
  rfl

theorem Good.interior_at (h : s.Good left e) (hu : Stops n u)
    {U : Matrix J J ℝ} (hs : Uᵀ = U) (w : Word) :
    innerM (effect (tensors s.Y U) (cut s.base b u w)) (s.route.front * cut s.full b u w) +
      innerM (s.train b (tensors s.Y U) false u w - s.train b (tensors s.Y U) true u w)
        (s.Tᵀ * cut s.base b u w) =
      box s.interior U (cut s.full b u w) := by
  rw [interior,box_add_left,train_open _ _ hu,train_closed,h.rear_at b hu,h.base_at b hu,
    inner_box _ hs,effect_tensor,inner_trace,transpose_mul,transpose_transpose,transpose_mul,hs]
  simp only [coeff,box,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]

theorem Good.interior_eq (h : s.Good left e) (hu : Stops n u)
    {U : Matrix J J ℝ} (hs : Uᵀ = U) :
    weigh (tensors s.Y U) (forward b s left e false u) +
      weigh (tensors s.Y U) (s.later b false u) =
      nodes n (value (cut s.full b u) s.interior U) := by
  rw [h.forward_eq b hu,later_eq _ _ hu,← map_add,use_open]
  apply congrArg (nodes n)
  funext w
  exact h.interior_at b hu hs w

omit [Fintype H] [DecidableEq I] in
theorem later_closed (s : SideData I K H) (u : Series) (D : Joint I J) :
    weigh D (s.later b true u) = 0 := by
  have he : s.later b true u = 0 := by
    funext i k
    simp [later,further]
  rw [he,map_zero]

end SideData
end
end Theory.KitaevCut.Inset.Ends.Line
