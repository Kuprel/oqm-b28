import InsetLineTest

/-!
# From the four storage tests and the boundary to all word lengths

The proof uses the same storage matrices at every depth. In the final
inequality the right metric supplies the normalization by the squared
amplitude of the input.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Theory.KitaevCut.Inset.Ends.Line.Table
open Matrix Galerkin Transfer
noncomputable section

variable {I J K L H G : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype H] [Fintype G] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    [DecidableEq H] [DecidableEq G]
variable {p : Table I J K L H G} {e m r : ℝ} {n : ℕ} {u : Series}

theorem Ready.bound (hp : p.Ready e) (w : p.Tests) (hs : p.s.Stable) (ht : p.t.Stable)
    (hu : Stops n u) (hv : Pure 1 u) (hz : u [] = 0) :
    p.γ * nodes n (value (cut p.s.base p.t.base u) p.s.vac p.t.Y) ≤
    fullValue (hs.system p.t.base ht.base false) (ht.system p.s.base hs.base true)
      p.T p.C e 1 u := by
  have h := hp.edge w hu hv hz
  rw [first,last,hp.left.primary_eq hu,
    hp.right.secondary_eq hu hv hp.back hp.rear hp.low hp.separated hp.off hp.sym hp.even hp.odd
      hp.beta.ne',hp.left.raised_eq p.t.base hu hp.sym',seam] at h
  rw [T,hp.left.total hp.right hs ht hu hv hp.low hp.back hp.sym hp.sym' hp.main hp.corr]
  simp only [pick] at h
  linarith only [h]

def action (p : Table I J K L H G) (r : ℝ) :=
  multiplier r (p.s.base.col true) (p.t.base.col false) p.T p.C

def approx (p : Table I J K L H G) (r : ℝ) :=
  boundarySymbol r (p.s.parts false) (p.t.parts true)

theorem Ready.estimate (hp : p.Ready e) (w : p.Tests) (hs : p.s.Stable) (ht : p.t.Stable)
    (hopp : opposite p.s.base.tag p.T)
    (hm : Stores (p.t.base.side false) (p.t.Y - m • unitForm p.t.base.read))
    (hr : r ≠ 0) {j : ℕ} (hu : Short j u) (hv : Pure 1 u) (hz : u [] = 0) :
    p.γ * m * amp r u ^ 2 ≤ pair r ((p.action r).act u) (plus e u + (p.approx r).act u) := by
  have h := cost_min (Basis.sound hp.low true) (Basis.sound hp.back false) hm hu r
  rw [cost,← cut_states (weighted_stops hu r)] at h
  rw [action,T,approx,full_pair (hs.system p.t.base ht.base false) (ht.system p.s.base hs.base true)
    hs.base ht.base hp.low hu hz hv hr (tensors_sym hp.sym hp.sym') hopp,
    _root_.mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left h hp.gamma)
    (hp.bound w hs ht (weighted_stops hu r) (hv.weight r) (by simp [coord,hz]))

end
end Theory.KitaevCut.Inset.Ends.Line.Table
