import RenewalEndFinite

/-!
# The transpose of concatenation on finite inputs

The peel operators in a multiplier are defined by infinite sums.
On a finitely supported input only finitely many depths contribute.
Right peeling reads the matching series in reverse physical order.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Transfer Galerkin
noncomputable section

variable {n : ℕ} {u : Series}

theorem Stops.bit (h : Stops (n+1) u) (d i : Bool) : Stops n (takeBit d i u) := by
  intro w hw
  cases d
  · exact h (i :: w) (by simpa)
  · exact h (w ++ [i]) (by simpa)

theorem Stops.removing (h : Stops n u) (d : Bool) (f : Series) (k : ℕ) (w : Word)
    (hl : n ≤ k + w.length) : remove d k f u w = 0 := by
  induction k generalizing f u n with
  | zero => simp [remove,h w (by simpa using hl)]
  | succ k ih =>
    have hm : Stops (n-1+1) u := fun w hw => h w (by omega)
    rw [remove,Pi.add_apply,ih (hm.bit d false) _ (by omega),
      ih (hm.bit d true) _ (by omega),add_zero]

theorem Stops.sum_peel (h : Stops n u) (d : Bool) (f : Series) (w : Word) :
    Summable (fun k => remove d k f u w) :=
  summable_of_ne_finset_zero (s := Finset.range n) (fun k hk =>
    h.removing d f k w (by simp at hk; omega))

theorem Stops.peeling (h : Stops n u) (d : Bool) (f : Series) : Stops n (peel d f u) := by
  intro w hw
  have hz : (fun k => remove d k f u w) = 0 := funext fun k => h.removing d f k w (by omega)
  rw [peel,hz]
  exact tsum_zero

theorem Stops.next (h : Stops (n+1) u) (d : Bool) (f : Series) :
    peel d f u = f [] • u + peel d (tailAt false f) (takeBit d false u) +
      peel d (tailAt true f) (takeBit d true u) := by
  funext w
  rw [peel,(h.sum_peel d f w).tsum_eq_zero_add]
  simp only [remove,Pi.add_apply,peel]
  rw [((h.bit d false).sum_peel d _ w).tsum_add ((h.bit d true).sum_peel d _ w),
    ← add_assoc]

theorem Stops.mirror (h : Stops n u) : Stops n (reflected u) := by
  intro w hw
  exact h w.reverse (by simpa)

theorem reverse_remove (f u : Series) (k : ℕ) (w : Word) :
    remove true k f u w = remove false k f (reflected u) w.reverse := by
  induction k generalizing f u with
  | zero => simp [remove,reflected]
  | succ k ih =>
    have hr (i : Bool) : takeBit false i (reflected u) = reflected (takeBit true i u) := by
      funext v
      simp [takeBit,reflected,tailAt,fromRight]
    rw [remove,remove,Pi.add_apply,Pi.add_apply,hr,hr,← ih,← ih]

theorem reverse_peel (f u : Series) :
    peel true f u = reflected (peel false f (reflected u)) := by
  funext w
  exact tsum_congr (fun k => reverse_remove f u k w)

end
end Theory.KitaevCut.Renewal.Ends
