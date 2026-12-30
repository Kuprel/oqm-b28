import RenewalJointSum

/-!
# The overlap matrix for the projected multiplier

The unbounded collection of disjoint middle words cancels. On even
inputs the difference is a finite sum of products of two center
coordinates with a coefficient matrix C minus the strict crossing.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Galerkin Transfer Matrix
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {r : ℝ} {u v : Series} {n : ℕ} {c : Row} {m : Model I J}

namespace Model

def difference (m : Model I J) (r : ℝ) (u : Series) :=
  (m.action r).act u - (m.right r).act ((m.left r).act u)

def overlap (m : Model I J) :=
  m.correction - crossing m.data.a m.data.b m.Y m.data.base

set_option maxHeartbeats 500000 in
theorem Valid.pair_error (h : m.Valid c) (hu : Stops n u) (hv : Stops n v)
    (hs : Step u) (hr : 1 < r) :
    pair r v (m.difference r u) =
      ∑ x, ∑ y, m.overlap x y *
        patch n r (m.data.a.col true) (m.data.b.col false) u v x y := by
  have hr0 : 0 < r := by linarith
  have hp := h.leftStable.margin true
  have hq := h.rightStable.margin false
  have ha : (m.action r).Decay r := mult_decay hr0 hp hq _ _
  have hl : (m.left r).Decay r := left_decay hr0 _ hp _
  have hb : (m.right r).Decay r := metric_decay hr0 _ hq _
  have hw := (Transfer.Symbol.regular ha hr).stay hr (hu.weighted r)
  have hw' := (Transfer.Symbol.regular hb hr).stay hr
    ((Transfer.Symbol.regular hl hr).stay hr (hu.weighted r))
  rw [difference,pair_sub (hv.weighted r) hw hw',action,right,left,
    no_projection hu hs r (h.forms.left.pure true) (h.forms.right.pure false) h.odd h.off,
    action_pair hu hv hr0.ne',product_move hu hv hr hp hq m.Y h.second,
    product_joint h.leftStable h.rightStable hu hv hr m.Y _ h.first,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [overlap,Matrix.sub_apply]
  ring

end Model

def covector (r : ℝ) (p : I → Series) (q : J → Series) (x : I × J) : Series :=
  coord r⁻¹ (p x.1 ⋆ᵣ q x.2)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem covector_weight {p : I → Series} {q : J → Series}
    (hp : ∀ i, Fast (p i)) (hq : ∀ j, Fast (q j)) (hr : 0 < r) (x : I × J) :
    Weighted r (covector r p q x) := by
  obtain ⟨s,hs,h⟩ := margin_shift ((hp x.1).cat (hq x.2)) (inv_pos.mpr hr)
    (mul_inv_cancel₀ hr.ne')
  exact h.restrict hr.le hs.le

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem covector_inner (hu : Stops n u) (hr : r ≠ 0) (p : I → Series) (q : J → Series)
    (x : I × J) : pair r (covector r p q x) u = splitAt n r p q u x [] := by
  rw [pair_comm,pair_along hu,covector,coord_cancel hr,splitAt,branch,letter,empty_mul]

end
end Theory.KitaevCut.Renewal.Ends
