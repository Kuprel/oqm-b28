import RenewalDelays

/-!
# The residual representation in Section 22

The fields are the five row blocks in order, with the two scalar
entries of the fourth block named individually. They are advanced
by the unweighted transition. The radius enters the storage test.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Machine
noncomputable section

structure Slots (E : Type) where
  prefixRow : E
  nextRow : E
  splitRow : E
  delayY : ℝ
  delayX : ℝ
  finalRow : E

namespace Model

variable {E : Type} [AddCommGroup E] [Module ℝ E] (M : Model E) (e : ℝ)

def initial : Slots E :=
  ⟨M.a,(e+2) • M.a,M.a,M.b M.a,0,(-e) • M.T true M.p⟩

def endValue (z : Slots E) :=
  2 * M.b (M.T true z.splitRow) + e * M.q (M.T true z.splitRow) -
  2 * z.delayX + M.b z.finalRow

def next : Bool → Slots E → Slots E
  | false,z =>
    ⟨M.T false z.prefixRow, e • M.T false z.prefixRow, M.T false z.splitRow,0,0,
      M.T true z.nextRow + (-2*z.delayX) • M.a + M.T false z.finalRow⟩
  | true,z =>
    ⟨-M.T true z.prefixRow, (-(e+2)) • M.T true z.prefixRow, M.T true z.splitRow,
      M.b (M.T true z.splitRow), M.b z.splitRow,
      M.T false z.nextRow + (-2*z.delayY) • M.a + M.T true z.finalRow +
        e • (M.b z.splitRow • M.p - M.q z.splitRow • M.a)⟩

def description (z : Slots E) : Series :=
  marked e (M.read z.prefixRow M.b) + toggle (M.read z.nextRow M.b) +
  M.interior e z.splitRow + z.delayY • M.delayY + z.delayX • M.delayX +
  M.read z.finalRow M.b

theorem description_nil (z : Slots E) : M.description e z [] = M.endValue e z := by
  simp [description,marked,interior_nil,endValue,delayX,delayY]
  ring

theorem description_step (i : Bool) (z : Slots E) :
    tailAt i (M.description e z) = M.description e (M.next e i z) := by
  cases i
  · simp only [description,tailAt_add,tailAt_smul,mark_first,tailAt_toggle0,
      read_head,interior_zero,M.delay_left.1,M.delay_left.2,next,
      read_smul,toggle_smul,read_add,W]
    module
  · have hn (z : E) : M.read (-z) M.b = (-1:ℝ) • M.read z M.b := by
      rw [← M.read_smul,neg_one_smul]
    have hm (f : Series) : marked e ((-1:ℝ) • f) = (-1:ℝ) • marked e f := by
      rw [marked,marked,charge_smul,toggle_smul]
      module
    simp only [description,tailAt_add,tailAt_smul,mark_second,tailAt_toggle1,
      read_head,interior_one,M.delay_right.1,M.delay_right.2,next,
      hn,hm,read_smul,toggle_smul,read_add,W]
    module

theorem expansion (z : Slots E) :
    series (M.next e) (M.endValue e) z = M.description e z :=
  identify (M.next e) (M.endValue e) _ (M.description_nil e) (M.description_step e) z

theorem output {r : ℝ} (hr : 1 < r) (hs : M.Stable r) (he : M.Ends) :
    series (M.next e) (M.endValue e) (M.initial e) = G e M.W := by
  have hi : M.read M.a (M.hit ((2:ℝ) • M.b + e • M.q)) =
      (2:ℝ) • M.read M.a (M.hit M.b) + e • M.read M.a (M.hit M.q) := rfl
  rw [M.expansion, G, equation, rightRun, left_sum hr hs he, right_sum hr hs he,
    right_hit]
  simp only [description, initial, interior, delayX, delayY,W,proj,end_strip,read_last,
    read_smul,read_nil,hi,read_head,marked,plus,toggle_smul]
  simp only [add_mul,mul_add,mul_smul,smul_mul,assoc,mul_empty,empty_mul]
  module

theorem small {r R : ℝ} {X : Slots E → ℝ} (hr : 1 < r) (hs : M.Stable r)
    (he : M.Ends) (hx : Storage (M.next e) r (M.endValue e) X)
    (hR : 0 ≤ R) (ht : X (M.initial e) ≤ R^2) : AtMost r R (G e M.W) := by
  rw [← M.output e hr hs he]
  exact hx.output hR ht

end Model
end
end Theory.KitaevCut.Renewal.Machine
