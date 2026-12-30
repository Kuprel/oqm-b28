import RenewalEndCheck

/-!
# Producing the two auxiliary form estimates from local tests

After the split identities have been checked, the lower bounds
follow from the finite matrix inequalities for the two ends.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J L R : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype R]

structure Even (a : Side I L) (b : Side J R) (f : Forms I J) (e r : ℝ) (V : Series)
    (c : Row) (A U Y : Transfer.Symbol) : Prop where
  tests : Checks a b f c.m c.g 1
  above : Stores b (c.P • unitForm b.vac - f.base)
  metric : ∀ {j : ℕ} {u : Series}, Short j u →
    pair r (U.act u) u = cost a b j r u (unitForm a.vac) f.base
  split : ∀ {j : ℕ} {u : Series}, Short j u → Step u →
    evaluate a b f j r u =
      pair r (A.act u) (derivG e V u) - c.η * pair r (A.act u) (Y.act u)

structure Odd (a : Side I L) (b : Side J R) (f : Forms I J) (e r : ℝ)
    (c : Row) (A X : Transfer.Symbol) (S : Finset Word) : Prop where
  tests : Checks a b f c.m c.g (-1)
  split : ∀ {j : ℕ} {u : Series}, Short j u → grade u = -u →
    evaluate a b f j r u = pair r (A.act u) (plus e u + X.act u) +
      ∑ w ∈ S, Lengths.point r (A.act u) w

variable {a : Side I L} {b : Side J R} {f : Forms I J} {e r : ℝ} {c : Row}
variable {A U X Y : Transfer.Symbol} {V W : Series} {S : Finset Word}

theorem Even.window (h : Even a b f e r V c A U Y) :
    Window r c.m c.P U.act :=
  cost_window h.tests.left h.tests.right h.tests.metric h.above h.metric

theorem Even.aux (h : Even a b f e r V c A U Y) (hy : Y.Decay r)
    (ho : ∀ {j : ℕ} {u : Series}, Short j u → Step u →
      AtMost r (c.d * amp r u) (A.act u - U.act (Y.act u))) :
    Tree.Auxiliary e r V c A U := by
  refine ⟨Y,hy,?_⟩
  intro j u hu hs
  exact ⟨ho hu hs, (h.split hu hs) ▸ h.tests.even hu hs r⟩

theorem Odd.aux (h : Odd a b f e r c A X S) (hx : X.Decay r) :
    Tree.OddAux e r c A := by
  refine ⟨X,hx,?_⟩
  intro j u hu hs
  exact ⟨S,(h.split hu hs) ▸ h.tests.odd hu hs r⟩

end
end Theory.KitaevCut.Renewal.Ends
