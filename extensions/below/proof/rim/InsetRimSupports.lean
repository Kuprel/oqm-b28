import InsetRimCase

/-!
# Recovering all four strict storage bounds
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
namespace Theory.KitaevCut.Inset.Machine.Iron
open Matrix Ends Ends.Line
noncomputable section

theorem Storage.Represents.relax {I : Type} [Fintype I] [DecidableEq I] {p : Frame I}
    {s : Storage} {a : Basis I} {D : Matrix I I ℝ} (h : s.Represents p a D Storage.fine) :
    s.Represents p a D Storage.tiny := by
  have hd : Storage.fine ≤ Storage.tiny := by norm_num [Storage.fine,Storage.tiny]
  exact ⟨h.port.widen hd,h.cost.widen hd⟩

theorem average_sym {I : Type} (X : Matrix I I ℝ) :
    (average X)ᵀ = average X := by
  simp only [average,transpose_smul,transpose_add,transpose_transpose,add_comm]

namespace Setting
variable (p : Setting)

structure Known : Prop extends p.Basic where
  a : p.A.Checked p.h.n
  b : p.B.Checked p.g.n
  w : p.W.Checked i.n
  v : p.V.Checked j.n
  wRep : p.W.Represents i p.a (p.Y + p.Z) Storage.fine
  vRep : p.V.Represents j p.b p.U Storage.fine
  front : Strong p.a
  back : Strong p.b
  l : Strong p.front.b
  r : Strong p.back.b

structure Large : Prop where
  left : p.A.Represents p.h p.sheet.s.full p.sheet.first Storage.tiny
  right : p.B.Represents p.g p.sheet.t.full p.sheet.last Storage.tiny

variable {p}
theorem Basic.first_sym (h : p.Basic) : p.sheet.firstᵀ = p.sheet.first := by
  have hs : p.sheet.Zᵀ = p.sheet.Z := h.extra.sym
  simp only [Table.first,SideData.primary,SideData.raised,SideData.main,average_sym,
    SideData.delta,SideData.vac,unitForm,pull,transpose_sub,transpose_smul,transpose_add,
    transpose_mul,transpose_one,transpose_transpose,hs,Matrix.mul_assoc]

theorem Basic.last_sym (h : p.Basic) : p.sheet.lastᵀ = p.sheet.last := by
  have hs : p.sheet.t.Yᵀ = p.sheet.t.Y := h.upper.sym
  simp only [Table.last,SideData.secondary,SideData.main,average_sym,pull,transpose_add,
    transpose_smul,transpose_mul,transpose_transpose,hs,Matrix.mul_assoc]

theorem Known.symW (h : p.Known) : (p.Y+p.Z)ᵀ = p.Y+p.Z := by
  have hy : p.Yᵀ = p.Y := h.low.sym
  have hz : p.Zᵀ = p.Z := h.extra.sym
  rw [transpose_add,hy,hz]

theorem Known.frontStable (h : p.Known) : p.sheet.s.Stable := ⟨h.front.stable,h.l.stable⟩
theorem Known.backStable (h : p.Known) : p.sheet.t.Stable := ⟨h.back.stable,h.r.stable⟩

theorem Known.supports (h : p.Known) (g : p.Large) : p.sheet.Supports := by
  have ha : p.h.n ≤ 512 := by rw [h.sizeL]; decide
  have hb : p.g.n ≤ 512 := by rw [h.sizeR]; decide
  refine ⟨h.a.sound ha g.left h.first_sym,h.b.sound hb g.right h.last_sym,
    h.v.sound (by decide) h.vRep.relax h.upper.sym,
    h.w.sound (by decide) h.wRep.relax h.symW,
    h.a.safe (ha.trans (by decide)),h.b.safe (hb.trans (by decide)),
    h.v.sym,h.w.sym,aligned_grade h.low,aligned_grade h.upper,h.margin⟩

end Setting
end
end Theory.KitaevCut.Inset.Machine.Iron
