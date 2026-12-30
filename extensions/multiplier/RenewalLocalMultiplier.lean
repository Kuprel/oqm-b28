import RenewalMultiplier

/-!
# Combining the finite multiplier and end data

Symmetry, exchange of parity, decay and the right window follow from
the matrix hypotheses. The two identities involving products of
multipliers remain to be supplied by the calculation of the symbols.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Transfer Galerkin
noncomputable section

structure Model (I J : Type) where
  data : Data I J
  Y : Matrix I I ℝ
  correction : Joint I J

namespace Model

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def action (m : Model I J) (r : ℝ) :=
  multiplier r (m.data.a.col true) (m.data.b.col false)
    (tensors m.Y m.data.base) m.correction

def right (m : Model I J) (r : ℝ) := metric r (m.data.b.col false) m.data.base

def left (m : Model I J) (r : ℝ) := leftOp r (m.data.a.col true) m.Y

structure Valid (m : Model I J) (c : Row) : Prop where
  min : 0 < c.m
  gap : c.m < c.P
  forms : m.data.Valid c.m c.g 1
  above : Stores (m.data.b.side false) (c.P • unitForm m.data.b.read - m.data.base)
  leftStable : m.data.a.Stable
  rightStable : m.data.b.Stable
  first : m.Yᵀ = m.Y
  second : m.data.baseᵀ = m.data.base
  corr : m.correctionᵀ = m.correction
  odd : switch m.data.a.tag m.data.b.tag (tensors m.Y m.data.base)
  off : switch m.data.a.tag m.data.b.tag m.correction

variable {m : Model I J} {e r : ℝ} {c : Row} {V W : Series}

def Split (m : Model I J) (e r : ℝ) (c : Row) (V : Series) : Prop :=
  ∀ {j : ℕ} {u : Series}, Short j u → Step u → m.data.total j r u =
    pair r ((m.action r).act u) (derivG e V u) -
    c.η * pair r ((m.action r).act u) ((m.left r).act u)

theorem Valid.even (h : m.Valid c) (hr : r ≠ 0) (hs : m.Split e r c V) :
    EvenTest e r V c (m.action r) (m.right r) (m.left r) := by
  apply h.forms.even h.above _ hs
  intro j u hu
  exact metric_eq hr (h.forms.left.read_col true) (n := depth j) hu _ _

theorem Valid.endpoint (h : m.Valid c) (hr : 0 < r) (hd : Tree.Difference e r c.K W V)
    (ho : LinkError r c.d (m.action r) (m.right r) (m.left r)) (hs : m.Split e r c V) :
    AtRadius e r W c (m.action r) (m.right r) := by
  have hp := h.leftStable.margin true
  have hq := h.rightStable.margin false
  exact ⟨h.min,h.gap,mult_decay hr hp hq _ _,
    mult_sym hr.ne' _ _ (tensors_sym h.first h.second) h.corr,
    mult_flip hr.ne' (h.forms.left.pure true) (h.forms.right.pure false) h.odd h.off,
    metric_decay hr _ hq _,metric_symmetric hr.ne' _ h.second,
    V,m.left r,hd,left_decay hr _ hp _,ho,h.even hr.ne' hs⟩

end Model
end
end Theory.KitaevCut.Renewal.Ends
