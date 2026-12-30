import InsetPlateInner

/-!
# Writing three adjacent moments on the columns of a common matrix

For a fixed end, the first column records the vacuum on the opposite
end. The two blocks that follow record its children. The section
equation recovers the full center.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix Ends.Basis
noncomputable section
variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
    {s : SideData I K H} {a : Basis I} {b : Basis J} {x : Triple I J}

def Triple.spread (x : Triple I J) (b : Basis J) : Matrix I (Extra J) ℝ :=
  Matrix.of fun i => Sum.elim ((x.x * b.readᵀ) i) (fun y => x.z y.1 i y.2)

omit [Fintype K] in
theorem Triple.spread_mul (x : Triple I J) (b : Basis J) (P : Matrix K I ℝ)
    (y : Triple K J) (h : P*x.x = y.x) (g : ∀ d, P*x.z d = y.z d) :
    P * x.spread b = y.spread b := by
  ext i (j|⟨d,j⟩)
  · change (P*(x.x*b.readᵀ)) i j = (y.x*b.readᵀ) i j
    rw [← Matrix.mul_assoc,h]
  · exact congrArg (fun M : Matrix K J ℝ => M i j) (g d)

variable [DecidableEq J]

omit [Fintype I] in
theorem Triple.spread_child (x : Triple I J) (b : Basis J) (d : Bool) :
    x.spread b * (b.ports.child d)ᵀ = x.z d := by
  ext i j
  simp [spread,ports,Matrix.mul_apply]

omit [Fintype I] in
theorem Triple.spread_eq (x : Triple I J) (b : Basis J) :
    x.spread b * b.ports.rootᵀ =
      x.x*b.readᵀ*b.initialᵀ + x.z false*(b.trans false)ᵀ + x.z true*(b.trans true)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply,spread,ports,of_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,Sum.elim_inl,Sum.elim_inr,transpose_apply,Matrix.add_apply]
  abel

variable [DecidableEq I]

theorem Triple.Fit.spread_root (h : x.Fit a b) : x.spread b * b.ports.rootᵀ = x.x := by
  have he : (1-b.initial*b.read) * x.xᵀ = b.trans false * (x.z false)ᵀ +
      b.trans true * (x.z true)ᵀ := h.after
  have hh := congrArg Matrix.transpose he
  simp only [transpose_mul,transpose_add,transpose_sub,transpose_transpose,transpose_one,
    Matrix.mul_sub, Matrix.mul_one] at hh
  rw [Triple.spread_eq,add_assoc,← hh,Matrix.mul_assoc]
  abel

theorem Triple.term_eq (h : x.Fit a b) (D P : Matrix I I ℝ) (F U : Matrix J J ℝ) :
    x.term D P F U = box P F x.x + box D (test b.ports U F) (x.spread b) := by
  have hb (V : Matrix J J ℝ) (R : Matrix J (Extra J) ℝ) :
      box D (pull R V) (x.spread b) = box D V (x.spread b * Rᵀ) := by
    rw [← box_swap,← box_swap D V,box_map,transpose_mul,transpose_transpose]
  rw [Triple.term,remainder,test,box_add_right,box_add_right,hb,hb,hb,h.spread_root,
    Triple.spread_child,Triple.spread_child]
  abel

variable [DecidableEq H] {X : Triple H J}

omit [Fintype K] [Fintype I] [DecidableEq I] in
theorem SideData.Lift.spread_low (h : s.Lift b x X) : s.route.low * X.spread b = x.spread b :=
  X.spread_mul b s.route.low x h.root h.child

def relation (a : Basis I) (b : Basis J) (W : Matrix I (Extra J) ℝ) :=
  (1-a.initial*a.read) * (W*b.ports.rootᵀ) -
    a.trans false * (W*(b.ports.child false)ᵀ) - a.trans true * (W*(b.ports.child true)ᵀ)

theorem Triple.Fit.constrained (h : x.Fit a b) : relation a b (x.spread b) = 0 := by
  have he : (1-a.initial*a.read) * x.x = a.trans false * x.z false + a.trans true * x.z true :=
    h.before
  rw [relation,h.spread_root,Triple.spread_child,Triple.spread_child,he,add_sub_cancel_left,
    sub_self]

end
end Theory.KitaevCut.Inset.Ends.Line
