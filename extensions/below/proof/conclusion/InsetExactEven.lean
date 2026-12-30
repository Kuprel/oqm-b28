import InsetBeamCross
import InsetDirectSolve
import InsetDirectQuality0
import InsetDirectQuality1

/-!
# Exact factorization on even inputs with zero constant term

Only columns of even parity occur in the middle contraction. On
those columns the symmetric completion is the original crossing.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7200
namespace Theory.KitaevCut.Inset.Ends
open Matrix Galerkin Transfer Line
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {r : ℝ} {m : Model I J} {u v : Series} {n : ℕ}

namespace Model

structure Complete (m : Model I J) : Prop where
  left : m.data.a.Valid
  right : m.data.b.Valid
  first : m.Yᵀ = m.Y
  second : m.data.baseᵀ = m.data.base
  a : m.data.a.Stable
  b : m.data.b.Stable
  main : switch m.data.a.tag m.data.b.tag (tensors m.Y m.data.base)
  cross : m.correction = finishCross m.data.a.tag m.data.b.tag
    (crossing m.data.a m.data.b m.Y m.data.base)

theorem Complete.off (h : m.Complete) : switch m.data.a.tag m.data.b.tag m.correction := by
  rw [h.cross]
  exact finishCross_switch (crossing_switch h.left h.right h.main)

theorem Complete.sym (h : m.Complete) : m.correctionᵀ = m.correction := by
  rw [h.cross]
  exact finishCross_sym (crossing_switch h.left h.right h.main)

theorem Complete.pairing (h : m.Complete) (hu : Stops n u) (hv : Stops n v)
    (hs : Step u) (hr : 1 < r) :
    pair r v ((m.action r).act u) =
    pair r v ((m.right r).act ((m.left r).act u)) := by
  have hp := h.a.margin true
  have hq := h.b.margin false
  have h0 : r ≠ 0 := by linarith
  rw [Model.action,Model.right,Model.left,
    no_projection hu hs r (h.left.pure true) (h.right.pure false) h.main h.off,
    action_pair hu hv h0,product_move hu hv hr hp hq m.Y h.second,
    product_joint h.a h.b hu hv hr m.Y _ h.first]
  have ht : Pure 1 u := by simp [Pure,hs.even]
  have he := Ends.sector (h.left.pure true) (h.right.pure false) (ht.weight r) n []
  simp only [sign,mul_one] at he
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : m.data.a.tag y.1*m.data.b.tag y.2 = 1
  · rw [h.cross,finishCross_entry _ _ _ hy]
  · have hz : splitAt n r (m.data.a.col true) (m.data.b.col false) u y [] = 0 :=
      not_ne_iff.mp (mt (he y.1 y.2) hy)
    simp [patch,hz]

theorem Complete.factor (h : m.Complete) (hu : Stops n u) (hs : Step u) (hr : 1 < r) :
    (m.action r).act u = (m.right r).act ((m.left r).act u) := by
  apply by_pair (r := r) (by linarith) n
  intro k v hk hv
  exact h.pairing (hu.increase hk) hv hs hr

end Model

end
end Theory.KitaevCut.Inset.Ends
