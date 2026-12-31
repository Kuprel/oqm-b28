import InsetRimClean

/-!
# The common table at either of the two radii

Each table uses four storage witnesses. Its crossing is defined by
the exact mixed inverse on the even sector and transposed on the odd
sector. Its four test costs refer to the true real matrices.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace Theory.KitaevCut.Inset.Machine.Iron
open Matrix Ends Ends.Line Ends.Line.Rim

structure Setting where
  l : Rotor
  r : Rotor
  z : Shell.Rect
  β : ℝ
  A : Storage
  B : Storage
  W : Storage
  V : Storage

namespace Setting
variable (p : Setting)
noncomputable section
abbrev I := Fin 26
abbrev J := Fin 38
abbrev K := Rotor.Keys 26
abbrev L := Rotor.Keys 0
abbrev H := High p.l.left I K
abbrev G := High p.r.left J L
def i := Frame.ord 26
def j := Frame.ord 38
def h : Frame p.H := i.high (Rotor.layout 26) p.l.left
def g : Frame p.G := j.high (Rotor.layout 0) p.r.left

def front := p.l.spec 26 26
def back := p.r.spec 38 0

def Z := (Low.withZ p.l.s p.z).weighted 26
def Y := p.l.s.weighted 26
def U := p.r.s.weighted 38
def a := p.l.s.basis 26
def b := p.r.s.basis 38
def C := finishCross p.a.tag p.b.tag (crossing p.a p.b p.Y p.U)
def sheet : Table I J K L p.H p.G where
  s := p.front.side
  t := p.back.side
  C := p.C
  Z := p.Z
  A := p.A.held p.h
  B := p.B.held p.g
  W := p.W.held i
  V := p.V.held j
  β := p.β
  γ := (p.l.tax:ℝ)/100000

structure Basic : Prop where
  left : p.l.left = true
  right : p.r.left = false
  low : Vault.grading p.l.s 26 true
  upper : Vault.grading p.r.s 38 false
  extra : Vault.grading (Low.withZ p.l.s p.z) 26 false
  start : Clean p.front
  final : Clean p.back
  margin : 1/4 ≤ p.β

variable {p}

theorem Basic.ready (v : p.Basic) : p.sheet.Ready (12943/100000) := by
  have hl : p.front.l = true := v.left
  have hr : p.back.l = false := v.right
  have he : Rotor.eps.val = 12943/100000 := by norm_num [Rotor.eps,Coef.val]
  have hu := v.start.good
  have hw := v.final.good
  have hc := joint_switch v.low v.upper
  refine ⟨?_,?_,v.low.valid,v.upper.valid,v.start.large,v.final.large,
    v.low.sym,v.upper.sym,Low.odds v.low,Low.evens v.upper,Low.evens v.extra,
    v.final.odd hr,hc,finishCross_switch (crossing_switch v.low.valid v.upper.valid hc),
    lt_of_lt_of_le (by norm_num) v.margin,by change (0:ℝ) ≤ (p.l.tax:ℝ)/100000; positivity⟩
  · rw [← he,← hl]; exact hu
  · rw [← he,← hr]; exact hw

theorem Basic.opposite (v : p.Basic) : Ends.opposite p.a.tag p.sheet.T :=
  left_switch v.low p.U

theorem Basic.sym (v : p.Basic) : p.Cᵀ = p.C :=
  finishCross_sym (crossing_switch v.low.valid v.upper.valid (joint_switch v.low v.upper))

theorem Basic.sizeL (v : p.Basic) : p.h.n = 270 := by
  change layers p.l.left * 26 + (88+26) = 270
  rw [v.left]
  rfl
theorem Basic.sizeR (v : p.Basic) : p.g.n = 278 := by
  change layers p.r.left * 38 + (88+0) = 278
  rw [v.right]
  rfl

end
end Setting
end Theory.KitaevCut.Inset.Machine.Iron
