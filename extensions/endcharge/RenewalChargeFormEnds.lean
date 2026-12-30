import RenewalConjugateCharge

/-!
# The complete charge contribution to a parity test

All retained terms are end forms. The statement includes both signs
of the input and keeps the finite-rank correction.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {a : Basis I} {b : Basis J} {u : Series} {n : ℕ} {T C : Joint I J} {s r : ℝ}

def outerCharge (e s : ℝ) (a : Basis I) (b : Basis J) (u : Series) (k : PairIndex I J) :=
  localCharge e s k.1 (a.col true k.2.2.1) (b.col false k.2.2.2)
    (a.col true k.2.1.1) (b.col false k.2.1.2) u u

theorem separate_charge (hu : Stops n u) (hs : Pure s u) (ha : a.Valid)
    (e : ℝ) (b : Basis J) (k : PairIndex I J) :
    pair 1 (tile a b k u) (plus e u) = outerCharge e s a b u k + sameMiddle e a b u k :=
  charge_entry hu hu hs (ha.pure true _) e _ _ _ _

theorem sum_charge (hu : Stops n u) (hs : Pure s u) (ha : a.Valid)
    (ht : Tᵀ = T) (ho : opposite a.tag T) (e : ℝ) (b : Basis J) (C : Joint I J) :
    collectPairs T C (fun k => pair 1 (tile a b k u) (plus e u)) =
      collectPairs T C (outerCharge e s a b u) := by
  simp only [collectPairs,separate_charge hu hs ha,_root_.mul_add,Finset.sum_add_distrib]
  exact add_eq_left.mpr (middle_cancels hu ht ho e b C)

variable [DecidableEq I] [DecidableEq J]

theorem multiplier_charge (hu : Stops n u) (h0 : u [] = 0) (hs : Pure s u) (hr : r ≠ 0)
    (ha : a.Valid) (hl : a.Stable) (hb : b.Stable)
    (ht : Tᵀ = T) (ho : opposite a.tag T) (e : ℝ) (C : Joint I J) :
    pair r ((multiplier r (a.col true) (b.col false) T C).act u) (plus e u) =
    collectPairs T C (outerCharge e s a b (coord r u)) := by
  have hv : Fast (coord r (plus e u)) := (weighted_stop (hu.plus e) r).fast
  rw [multiplier_pair hl hb hu h0 hr T C hv]
  have h1 : plus e u [] = 0 := by simp [plus]
  simp [h1,coord_plus]
  exact sum_charge (weighted_stop hu r) (hs.weight r) ha ht ho e b C

end
end Theory.KitaevCut.Renewal.Ends
