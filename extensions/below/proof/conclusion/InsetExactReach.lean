import InsetExactEven

/-!
# Both uses of the zero overlap error
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7200
namespace Theory.KitaevCut.Inset.Ends
open Matrix Galerkin Transfer Line
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {r : ℝ} {m : Model I J} {u v : Series} {n : ℕ}


theorem empty_link {A U Y : Transfer.Symbol}
    (h : ∀ {j : ℕ} {u : Series}, Short j u → Step u → A.act u = U.act (Y.act u)) :
    LinkError r 0 A U Y := by
  have h0 (X : Matrix Empty Empty ℝ) : X.PosSemidef := by
    rw [Subsingleton.elim X 0]
    exact Matrix.PosSemidef.zero
  refine ⟨Empty,Empty,inferInstance,inferInstance,0,0,1,0,0,
    ⟨le_rfl,(fun i => nomatch i),(fun j => nomatch j),Matrix.PosDef.one,h0 _,h0 _,h0 _⟩,?_⟩
  intro j u hu hs
  rw [h hu hs,sub_self]
  simp [Ends.build]

namespace Model

structure Linked (m : Model I J) (c : Row) : Prop extends m.Complete where
  min : 0 < c.m
  gap : c.m < c.P
  exact : c.d = 0
  lower : Stores (m.data.b.side false) (m.data.base - c.m • unitForm m.data.b.read)
  upper : Stores (m.data.b.side false) (c.P • unitForm m.data.b.read - m.data.base)

variable {c : Row}

theorem Linked.metric (h : m.Linked c) (hr : 0 < r) :
    Window r c.m c.P (m.right r).act :=
  metric_window hr.ne' (Basis.sound h.left true) (Basis.sound h.right false) h.lower h.upper

theorem Linked.link (h : m.Linked c) (hr : 1 < r) :
    LinkError r c.d (m.action r) (m.right r) (m.left r) := by
  rw [h.exact]
  exact empty_link (fun {j} {_} hu hs => h.factor (n := depth j) hu hs hr)

theorem Linked.reach {e : ℝ} {W V : Series}
    (h : m.Linked c) (hr : 1 < r)
    (hd : Tree.Difference e r c.K W V) (hs : Machine.Bank.Estimate m e r c V) :
    Tree.End e r W c (m.action r) (m.right r) := by
  have p : 0 < r := by linarith
  have hp := h.a.margin true
  have hq := h.b.margin false
  refine ⟨h.min,h.gap,mult_decay p hp hq _ _,
    mult_sym p.ne' _ _ (tensors_sym h.first h.second) h.sym,
    mult_flip p.ne' (h.left.pure true) (h.right.pure false) h.main h.off,
    metric_decay p _ hq _,metric_symmetric p.ne' _ h.second,h.metric p,
    V,hd,m.left r,left_decay p _ hp _,?_⟩
  intro j u hu hv
  exact ⟨(h.link hr).bound p.le hu hv,hs hu hv⟩

end Model

end
end Theory.KitaevCut.Inset.Ends
