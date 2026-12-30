import InsetPlateTrial

/-!
# Linearity of the two loads

Only the central triple needs free coordinates. All contributions to
the linear loads and all imposed restrictions of the lifts are taken
column by column.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix Finset
noncomputable section
variable {I J K H N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H] [Fintype N]

def assemble (a : N → ℝ) (T : N → Triple I J) : Triple I J :=
  ⟨blend a (fun t => (T t).x),fun d => blend a (fun t => (T t).z d)⟩

variable (a : N → ℝ) (T : N → Triple I J) (X : N → Matrix I J ℝ)

omit [Fintype I] in
theorem mix_spread (b : Basis J) :
    blend a (fun t => (T t).spread b) = (assemble a T).spread b := by
  ext i (j|⟨d,j⟩)
  · change (∑ t, a t • (T t).spread b) i (.inl j) = (blend a (fun t => (T t).x)*b.readᵀ) i j
    rw [← blend_mul]
    simp only [blend,Matrix.sum_apply,Matrix.smul_apply,Triple.spread,of_apply,Sum.elim_inl]
  · simp only [blend_at,assemble,Triple.spread,of_apply,Sum.elim_inr]

omit [Fintype I] [Fintype J] in
theorem mix_marked (s : Basis I) :
    blend a (fun t => marked s (X t)) = marked s (blend a X) := by
  ext i j
  simp only [blend_at,marked,of_apply,Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => _root_.mul_left_comm ..)

theorem mix_effect (D : Joint I J) :
    blend a (fun t => effect D (X t)) = effect D (blend a X) := by
  ext i j
  simp only [blend_at,effect,of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => _root_.mul_left_comm ..))

namespace Table
variable {L G : Type} [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [DecidableEq L] [DecidableEq H] [DecidableEq G] (p : Table I J K L H G)

omit [Fintype H] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq L] [DecidableEq H] [DecidableEq G] in
theorem mix_front :
    blend a (fun t => p.frontCost (T t)) = p.frontCost (assemble a T) := by
  simp only [frontCost,SideData.gradient,SideData.firstDir,SideData.stripCost,
    SideData.atBit,SideData.facing,SideData.vacDir,SideData.crossingDir,corrected,assemble,
    ite_true,blend_add,blend_sub,blend_scale,blend_mul,mul_blend,mix_effect]

omit [Fintype K] [Fintype H] [Fintype G] [DecidableEq J] [DecidableEq K] [DecidableEq H] [DecidableEq G] in
theorem mix_back :
    blend a (fun t => p.backCost (T t)) = p.backCost (assemble a T) := by
  simp only [backCost,SideData.gradient,SideData.lastDir,SideData.stripCost,
    SideData.atBit,SideData.facing,SideData.crossingDir,corrected,assemble,Triple.turn,
    Bool.false_eq_true,ite_false,blend_add,blend_sub,blend_scale,blend_mul,mul_blend,
    blend_flip,mix_effect]

omit [Fintype H] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq L] [DecidableEq H] [DecidableEq G] in
theorem mix_left :
    blend a (fun t => p.leftLoad (T t)) = p.leftLoad (assemble a T) := by
  simp only [leftLoad,SideData.children,blend_add,mul_blend,blend_mul,blend_scale,
    mix_front,mix_marked,corrected,mix_effect,assemble]

omit [Fintype K] [Fintype H] [Fintype G] [DecidableEq J] [DecidableEq K] [DecidableEq H] [DecidableEq G] in
theorem mix_right :
    blend a (fun t => p.rightLoad (T t)) = p.rightLoad (assemble a T) := by
  simp only [rightLoad,blend_mul,mix_back]

end Table
end
end Theory.KitaevCut.Inset.Ends.Line
