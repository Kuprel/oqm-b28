import InsetRotorCommon

/-!
# An ordered arrangement of the long state space

The first five strips are the base, the two appended bits, the
short correlations, and the mask at one. There is a sixth strip on
the left for the mask at zero. The long correlations come last.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevCut.Inset.Ends.Line.Rim
open Matrix
def layers (l : Bool) : ℕ := if l then 6 else 5
abbrev High (l : Bool) (I K : Type) := (Fin (layers l) × I) ⊕ K

noncomputable section
variable {I K W : Type} {l : Bool}

def slot (i : ℕ) (A B C D E F : Matrix I W ℝ) :=
  if i = 0 then A else if i = 1 then B else if i = 2 then C else if i = 3 then D else
  if i = 4 then E else F

def fill (l : Bool) (A B C D E F : Matrix I W ℝ) (G : Matrix K W ℝ) :
    Matrix (High l I K) W ℝ :=
  Matrix.of (Sum.elim (fun x : Fin (layers l) × I => slot x.1.val A B C D E F x.2) G)

variable [DecidableEq I] [DecidableEq K]

def pick (l : Bool) (j : ℕ) : Matrix I (High l I K) ℝ :=
  if h : j < layers l then
    Matrix.of fun i x => if x = Sum.inl (⟨j,h⟩,i) then 1 else 0
  else 0

def far (l : Bool) : Matrix K (High l I K) ℝ :=
  Matrix.of fun k x => if x = Sum.inr k then 1 else 0

def route (l : Bool) : Chart I K (High l I K) where
  low := pick l 0
  ap d := pick l (if d then 2 else 1)
  front := pick l 3
  edge d := pick l (if d then 4 else 5)
  rear := far l

variable [Fintype I] [Fintype K]
theorem pick_mul (j : ℕ) (h : j < layers l) (X : Matrix (High l I K) W ℝ)
    (i : I) (w : W) :
    ((pick l j : Matrix I (High l I K) ℝ) * X) i w = X (Sum.inl (⟨j,h⟩,i)) w := by
  simp [Matrix.mul_apply,pick,h,ite_mul]

theorem far_mul (X : Matrix (High l I K) W ℝ) (k : K) (w : W) :
    ((far l : Matrix K (High l I K) ℝ) * X) k w = X (Sum.inr k) w := by
  simp [Matrix.mul_apply,far,ite_mul]

theorem proj (j : ℕ) (h : j < layers l)
    (A B C D E F : Matrix I W ℝ) (G : Matrix K W ℝ) :
    pick l j * fill l A B C D E F G = slot j A B C D E F := by
  ext i w
  exact pick_mul j h (fill l A B C D E F G) i w

@[simp] theorem far_fill (A B C D E F : Matrix I W ℝ) (G : Matrix K W ℝ) :
    far l * fill l A B C D E F G = G := by
  ext k w
  exact far_mul (fill l A B C D E F G) k w

theorem pick_none (I K : Type) [DecidableEq I] [DecidableEq K] :
    (pick false 5 : Matrix I (High false I K) ℝ) = 0 := by simp [pick,layers]

omit [Fintype I] [Fintype K] in
theorem pick_entry (j : ℕ) (i : I) (t : Fin (layers l)) (v : I) :
    (pick l j : Matrix I (High l I K) ℝ) i (Sum.inl (t,v)) =
      if t.val = j ∧ v = i then 1 else 0 := by
  by_cases h : j < layers l
  · simp [pick,h,Fin.ext_iff]
  · have ht : t.val ≠ j := by have := t.isLt; omega
    simp [pick,h,ht]

omit [Fintype I] [Fintype K] in
theorem pick_other (j : ℕ) (i : I) (k : K) :
    pick l j i (Sum.inr k) = 0 := by
  unfold pick
  split <;> simp

end
end Theory.KitaevCut.Inset.Ends.Line.Rim
