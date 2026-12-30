import InsetLineOrdered

/-!
# Moving a difference to the empty middle

The two extra blocks of columns represent appending a letter. They
allow us to add a telescoping difference to the left quadratic form.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
    {n : ℕ} {u : Series} {e : ℝ} {left : Bool}

def average (A : Matrix I I ℝ) := (2:ℝ)⁻¹ • (A + Aᵀ)

theorem box_sym (A : Matrix I I ℝ) {U : Matrix J J ℝ} (h : Uᵀ = U) (X : Matrix I J ℝ) :
    box Aᵀ U X = box A U X := by
  unfold box
  rw [← Matrix.trace_transpose (Xᵀ * A * X * U),transpose_mul,h,
    Matrix.trace_mul_comm U,transpose_mul,transpose_mul,transpose_transpose,← Matrix.mul_assoc]

theorem box_average (A : Matrix I I ℝ) {U : Matrix J J ℝ} (h : Uᵀ = U) (X : Matrix I J ℝ) :
    box (average A) U X = box A U X := by
  rw [average,box_scalar_left,box_add_left,box_sym _ h]
  ring

theorem box_map (A : Matrix I I ℝ) (U : Matrix J J ℝ) (B : Matrix I H ℝ) (X : Matrix H J ℝ) :
    box (pull B A) U X = box A U (B * X) := by
  simp only [box,pull,transpose_mul,Matrix.mul_assoc]

theorem box_swap (A : Matrix I I ℝ) (U : Matrix J J ℝ) (X : Matrix I J ℝ) :
    box U A Xᵀ = box A U X := by
  rw [box,box,transpose_transpose,Matrix.mul_assoc (X * U),Matrix.trace_mul_comm (X * U),
    ← Matrix.mul_assoc]

theorem cut_short (a : Basis I) (b : Basis J) (hu : Stops n u) :
    shortState n (cut a b u) := by
  classical
  rw [cut_states hu]
  exact states_short _ _ _ _

namespace SideData
variable {s : SideData I K H} (b : Basis J)
variable [DecidableEq I] [DecidableEq K]

theorem Good.inserted (h : s.Good left e) (hu : Stops n u) (w : Word) (d : Bool) :
    cut s.base b u (d::w) = s.route.ap d * cut s.full b u w := by
  rw [← h.ap_at b hu]
  ext i j
  exact congrFun (first_middle hu (s.base.col true i) (b.col false j) d) w

def delta (s : SideData I K H) (E : Matrix I I ℝ) :=
  pull s.route.low E - pull (s.route.ap false) E - pull (s.route.ap true) E

theorem Good.delta_value (h : s.Good left e) (hu : Stops n u)
    (E : Matrix I I ℝ) (U : Matrix J J ℝ) :
    value (cut s.full b u) (s.delta E) U = front (value (cut s.base b u) E U) := by
  funext w
  simp only [delta,value,front,box_sub_left,box_map,← h.inserted b hu,← h.base_at b hu]

def vac (s : SideData I K H) := unitForm s.base.read

def main (s : SideData I K H) (left : Bool) := average (s.raw left)

def raised (s : SideData I K H) := s.main true + (4:ℝ) • s.delta s.vac

theorem Good.raised_eq (h : s.Good true e) (hu : Stops n u) {U : Matrix J J ℝ} (hs : Uᵀ = U) :
    nodes n (value (cut s.full b u) (s.raised) U) =
    nodes n (value (cut s.full b u) (s.raw true) U) + 4 * box s.vac U (cut s.base b u []) := by
  have heq : value (cut s.full b u) s.raised U =
      value (cut s.full b u) (s.raw true) U +
      (4:ℝ) • front (value (cut s.base b u) s.vac U) := by
    rw [← h.delta_value b hu]
    funext w
    simp only [raised,main,value,box_add_left,box_scalar_left,box_average _ hs,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [heq,nodes_add,nodes_smul,((cut_short s.base b hu).stops s.vac U).left]
  rfl

end SideData
end
end Theory.KitaevCut.Inset.Ends.Line
