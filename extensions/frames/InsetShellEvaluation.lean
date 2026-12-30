import InsetShellFormula

/-!
# The exact sector and crossing entries
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
namespace Theory.KitaevCut.Inset.Machine.Shell.Data
open Ends Matrix Guard Finset
noncomputable section

variable (D : Data)

theorem stripe_eq (x y : I × J) :
    stripe D.L (D.left.matrix 26) (D.right.matrix 38) x y =
      (D.H x.1 x.2 y.1 y.2 : ℝ) / D.gUnit := by
  simp only [stripe,L,Side.matrix,of_apply,H,as_real,gUnit,Int.cast_mul,Int.cast_natCast,
    Finset.sum_div,mixed]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [div_mul_div_comm]
  ring

variable {D} {v : Minor.ListData}

def Valid.solves (h : D.Valid v) : D.model.Solves where
  left := sameInverse D.a D.a
  right := sameInverse D.b D.b
  joint := D.L
  left_spec := same_resolves h.p.stable h.p.stable
  right_spec := same_resolves h.q.stable h.q.stable
  joint_spec := h.resolver

theorem Valid.gpos (h : D.Valid v) : 0 < (D.gUnit : ℝ) := by
  have a := h.p.scale
  have b := h.q.scale
  have c := h.pos
  unfold gUnit
  positivity

theorem Valid.gram (h : D.Valid v) (x y : I × J) :
    h.solves.matrix x y =
      (D.G (x.1,x.2) (y.1,y.2):ℝ) / D.gUnit := by
  rw [Resolutions.matrix]
  change finiteGram D.L
    (h.solves.left *ᵥ seedPair (D.left.basis 26))
    (h.solves.right *ᵥ seedPair (D.right.basis 38)) x y = _
  rw [h.p.solution h.solves.left_spec,h.q.solution h.solves.right_spec]
  unfold Side.vector
  rw [two_cuts D.L h.p.sym,D.stripe_eq,D.stripe_eq]
  simp only [G,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Side.matrix,of_apply]
  have a : 0 < (D.left.scale:ℝ) := by exact_mod_cast h.p.scale
  have b : 0 < (D.right.scale:ℝ) := by exact_mod_cast h.q.scale
  have c : 0 < (D.unit:ℝ) := by exact_mod_cast h.pos
  simp only [gUnit,Int.cast_mul,Int.cast_natCast]
  field_simp

theorem Valid.contact (h : D.Valid v) (x y : I × J) :
    finiteCross D.L (D.left.weighted 26) (D.right.weighted 38) x y =
      (D.O (x.1,x.2) (y.1,y.2):ℝ) / ((D.unit:ℝ)*2^160) := by
  have c : 0 < (D.unit:ℝ) := by exact_mod_cast h.pos
  rw [cross_sum,O]
  simp only [as_real,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Side.weighted,L,of_apply,
    sub_div,Finset.sum_div]
  refine congrArg₂ (fun a b : ℝ => a-b) ?_ ?_
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [(h.one x.1 j i y.2).1.1]
    field_simp
  · field_simp

end
end Theory.KitaevCut.Inset.Machine.Shell.Data
