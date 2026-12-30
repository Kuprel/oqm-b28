import RenewalReaderOutput

/-!
# Comparing the actual columns with their coordinates

The choice of two lists of coefficients may depend on the column.
Only terms in the finite support of the two quadratic expressions
require tables.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

open _root_.Theory.KitaevCut.Renewal.Ends.Polynomial

variable {I J : Type}

structure Frame (I J : Type) where
  p : I → Series
  q : J → Series
  σ : I → ℝ
  τ : J → ℝ
  left : Series → I → ℝ
  right : Series → J → ℝ
  P : ∀ i, Rep (p i)
  Q : ∀ j, Rep (q j)
  first (i : I) : Tied (P i).graded ((P i).scale (σ i))
  last (j : J) : Tied (Q j).graded ((Q j).scale (τ j))

namespace Frame

def coordinates (a : Frame I J) : Polynomial.Coordinates I J :=
  ⟨a.p,a.q,a.σ,a.τ,a.left,a.right,fun i => (a.first i).sound,fun j => (a.last j).sound⟩

variable [Fintype I] [Fintype J]

def Checked (a : Frame I J) (k : Column) :=
  (∃ b : Rep k.1, Tied b (Rep.blend a.P (a.left k.1))) ∧
  (∃ b : Rep k.2, Tied b (Rep.blend a.Q (a.right k.2)))

theorem Checked.sound {a : Frame I J} {k : Column} (hc : a.Checked k) :
    a.coordinates.Encoded k := by
  obtain ⟨⟨b,hb⟩,⟨d,hd⟩⟩ := hc
  exact ⟨hb.sound,hd.sound⟩

structure Checks (s : ℝ) (P : Expr) (a : Frame I J) : Prop where
  first : Uses P.1 a.Checked
  last : Uses P.2 (fun k => a.Checked k.2)
  pos : ZeroTest P.1 (a.coordinates.restrict s)
  neg : ZeroTest P.1 (a.coordinates.restrict (-s))
  center : ZeroTest P.2 (a.coordinates.sections s)

theorem Checks.sound {s : ℝ} {P : Expr} {a : Frame I J} (h : Checks s P a) :
    Comparison s P a.coordinates := by
  refine ⟨?_,?_,h.pos,h.neg,h.center⟩
  · intro k hk
    exact ⟨(h.first k hk).1.sound,(h.first k hk).2.sound⟩
  · intro k hk
    exact ⟨(h.last k hk).1.sound,(h.last k hk).2.sound⟩

end Frame

def Reduced (s : ℝ) (P : Expr) :=
  ∃ (I J M : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype M)
    (a : Frame I J) (t : M → Shift), Frame.Checks s (P + move t) a

theorem Reduced.sound {s : ℝ} {P : Expr} (h : Reduced s P) : Certified s P := by
  obtain ⟨I,J,M,i,j,k,a,t,h⟩ := h
  exact ⟨I,J,M,i,j,k,a.coordinates,t,h.sound⟩

end
end Theory.KitaevCut.Renewal.Ends.Automata
