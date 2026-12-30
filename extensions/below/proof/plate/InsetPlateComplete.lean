import InsetPlateCenter

/-!
# The four storage tests and the reduced central inequality
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Theory.KitaevCut.Inset.Ends.Line.Table
open Matrix Machine.Iron Ends.Basis
noncomputable section
variable {I J K L H G N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype H] [Fintype G] [Fintype N] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [DecidableEq L] [DecidableEq H] [DecidableEq G] (p : Table I J K L H G)
    (T : N → Triple I J) (w : Trial I J H N) (v : Trial J I G N)

variable [DecidableEq N] {p T w v} {e : ℝ}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq N] in
theorem assemble_turn (a : N → ℝ) :
    (assemble a T).turn = assemble a (fun t => (T t).turn) := by
  simp only [assemble,Triple.turn,blend_flip]

theorem Boundary.tests (hb : p.Boundary T w v) (hp : p.Ready e)
    (hs : p.Supports) : p.Tests := by
  refine ⟨hs.first.psd,hs.one.psd,hs.last.psd,hs.two.psd,?_⟩
  intro c X R hc hx hr
  obtain ⟨a,rfl⟩ := hb.span c hc
  rw [hp.decompose hs.sym hs.sym' hx hr]
  have hl := w.apply p.s.full p.t.base p.s.route.low p.A p.leftCost (fun t => p.leftLoad (T t))
    (fun t => (T t).spread p.t.base) (X.spread p.t.base) a
    (hx.spread_low.trans (mix_spread _ _ _).symm)
    hx.fit.constrained (hx.fit.pure hs.other) hb.dim hb.sizeL hs.front
    (shorten_one hs.one) hb.left
  have ht : p.t.route.low * R.spread p.s.base =
      blend a (fun t => (T t).turn.spread p.s.base) := by
    rw [hr.spread_low,assemble_turn]
    exact (mix_spread _ _ _).symm
  have hh := v.apply p.t.full p.s.base p.t.route.low p.B p.rightCost (fun t => p.rightLoad (T t))
    (fun t => (T t).turn.spread p.s.base) (R.spread p.s.base) a ht
    hr.fit.constrained (hr.fit.pure hs.low) hb.dim hb.sizeR hs.back
    (shorten_pos hs.two hs.beta) hb.right
  have hf := score_gap a _ hb.safe
  rw [mix_left] at hl
  rw [mix_right] at hh
  rw [finalForm,score_add,score_add,middle_eq,frontPart,backPart] at hf
  linarith only [hl,hh,hf]

end
end Theory.KitaevCut.Inset.Ends.Line.Table
