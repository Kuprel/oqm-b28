import InsetPlateColumns

/-!
# The form on the free directions

Two sums of paired columns account for the two auxiliary spaces.
The two dual results pay for the two high-dimensional lifts.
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

def middle :=
  paired (fun t => (gram p.s.base p.s.aux)ᵀ * p.corrected (T t))
      (fun t => p.s.crossingDir p.t.base (T t).x) +
  paired (fun t => (gram p.t.base p.t.aux)ᵀ * (p.corrected (T t))ᵀ)
      (fun t => p.t.crossingDir p.s.base (T t).xᵀ) -
  (4:ℝ) • paired (fun t => p.s.vac * (T t).x * p.t.Y) (fun t => (T t).x)

def frontPart := w.result p.A p.leftCost (fun t => (T t).spread p.t.base)
def backPart := v.result p.B p.rightCost (fun t => (T t).turn.spread p.s.base)
def finalForm := p.middle T + p.frontPart T w + p.backPart T v

omit [Fintype G] [Fintype H] [DecidableEq H] [DecidableEq G] in
theorem middle_eq (a : N → ℝ) : score a (p.middle T) = p.smallPart (assemble a T) := by
  rw [middle,score_sub,score_add,score_smul,paired_score,paired_score,paired_score,smallPart,
    box_linear]
  simp only [SideData.center,SideData.crossingDir,corrected,assemble,mul_blend,blend_mul,
    blend_flip,mix_effect]

structure Supports : Prop where
  first : Safely (test p.s.full.ports p.first p.A)
  last : Safely (test p.t.full.ports p.last p.B)
  one : Safely p.leftCost
  two : Safely (test p.s.base.ports (p.s.Y+p.Z) p.W)
  front : Safely p.A
  back : Safely p.B
  sym : p.Vᵀ = p.V
  sym' : p.Wᵀ = p.W
  low : aligned p.s.base
  other : aligned p.t.base
  beta : 1/4 ≤ p.β

structure Boundary [DecidableEq N] : Prop where
  dim : Fintype.card N ≤ 1024
  span : ∀ c : Triple I J, c.Fit p.s.base p.t.base → ∃ a, c = assemble a T
  sizeL : Fintype.card H * Fintype.card (Extra J) ≤ 32768
  sizeR : Fintype.card G * Fintype.card (Extra I) ≤ 32768
  left : precise p.s.full.tag (extraTag p.t.base)
    (w.error p.s.full p.t.base p.s.route.low p.A p.leftCost (fun t => p.leftLoad (T t)))
  right : precise p.t.full.tag (extraTag p.s.base)
    (v.error p.t.full p.s.base p.t.route.low p.B p.rightCost (fun t => p.rightLoad (T t)))
  safe : (reflect (p.finalForm T w v) - (1/2^40:ℝ) • (1 : Matrix N N ℝ)).PosSemidef

end
end Theory.KitaevCut.Inset.Ends.Line.Table
