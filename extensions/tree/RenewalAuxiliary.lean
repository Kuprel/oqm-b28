import RenewalPerturbation

/-!
# Testing the form only at an auxiliary series

The derivative estimate on the starting series now follows from two
quadratic storage tests. The even form inequality uses the derivative
at the smaller auxiliary series in the finite matrix checks.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Tree
open Galerkin Transfer
noncomputable section

variable {e r : ℝ} {a b : Row} {A U : Transfer.Symbol} {W V : Series}

def Auxiliary (e r : ℝ) (V : Series) (a : Row) (A U : Transfer.Symbol) : Prop :=
  ∃ Y : Transfer.Symbol, Y.Decay r ∧ ∀ {j : ℕ} {u : Series}, Short j u → Step u →
    AtMost r (a.d * amp r u) (A.act u - U.act (Y.act u)) ∧
    a.g * amp r u ^ 2 ≤
      pair r (A.act u) (derivG e V u) - a.η * pair r (A.act u) (Y.act u)

theorem Auxiliary.even (h : Auxiliary e r V a A U)
    (hd : Difference e r a.K W V) (hr : 1 < r) (he : e ∈ Set.Icc (0:ℝ) 1)
    (hw : Margin r W) : EvenForm e r W a A.act U.act := by
  intro j u hu hs
  obtain ⟨Y,hy,hf⟩ := h
  obtain ⟨ho,hb⟩ := hf hu hs
  have hr0 : 0 ≤ r := by linarith
  have hz := (Transfer.Symbol.regular hy hr).stay hr (hu.weighted r)
  obtain ⟨D,hm⟩ := hw.changes hr e
  obtain ⟨_,hl,hw'⟩ := hw
  have hd' := hd.bound (hw'.restrict hr0 hl.le) hu hs.empty
  have hv := hd'.weighted.add (linear_growth hr he hm hu hs (amp_ball (hu.weighted r))).weighted hr0
  rw [sub_add_cancel] at hv
  exact ⟨Y.act u,derivG e V u,hz,hv,ho,hd',hb⟩

def OddAux (e r : ℝ) (a : Row) (A : Transfer.Symbol) : Prop :=
  ∃ X : Transfer.Symbol, X.Decay r ∧ ∀ {j : ℕ} {u : Series}, Short j u → grade u = -u →
    ∃ S : Finset Word, a.g * amp r u ^ 2 ≤ pair r (A.act u) (plus e u + X.act u) +
      ∑ w ∈ S, Lengths.point r (A.act u) w

theorem OddAux.test (h : OddAux e r a A) (hr : 1 < r) :
    ∃ B, 0 ≤ B ∧ OddTest e r B a A.act := by
  obtain ⟨X,hx,hf⟩ := h
  obtain ⟨B,hb⟩ := (Transfer.Symbol.regular hx hr).moment hr
  refine ⟨B,moment_nn hb,?_⟩
  intro j u hu hs
  obtain ⟨S,hS⟩ := hf hu hs
  refine ⟨plus e u + X.act u,S,?_,hS⟩
  rw [add_sub_cancel_left]
  exact hb.bound (by linarith) (amp_ball (hu.weighted r))

structure End (e r : ℝ) (W : Series) (a : Row) (A U : Transfer.Symbol) : Prop where
  low : 0 < a.m
  gap : a.m < a.P
  terms : A.Decay r
  sym : Symmetric r A.act
  flip : Exchanges A.act
  metricTerms : U.Decay r
  metricSym : Symmetric r U.act
  window : Window r a.m a.P U.act
  aux : ∃ V, Difference e r a.K W V ∧ Auxiliary e r V a A U

theorem End.boundary (h : End e r W a A U) (hr : 1 < r)
    (he : e ∈ Set.Icc (0:ℝ) 1) (hw : Margin r W) :
    Boundary e r W a A U := by
  obtain ⟨V,hg,hf⟩ := h.aux
  exact ⟨h.low,h.gap,h.terms,h.sym,h.flip,h.metricTerms,h.metricSym,h.window,hf.even hg hr he hw⟩

def TestsAt (e : ℝ) (a b : Row) (W : Series) :=
  ∃ A U H V : Transfer.Symbol, End e 1.0125 W a A U ∧ End e 1.01325 W b H V ∧
    OddAux e 1.01325 b H

theorem TestsAt.finite (h : TestsAt e a b W) (he : e ∈ Set.Icc (0:ℝ) 1)
    (hw : Margin 1.01325 W) :
    FiniteTests e a b W := by
  obtain ⟨A,U,H,V,ha,hb,ho⟩ := h
  exact ⟨A,U,H,V,ha.boundary (by norm_num) he (hw.below (by norm_num)),
    hb.boundary (by norm_num) he hw,ho.test (by norm_num)⟩

end
end Theory.KitaevCut.Renewal.Tree
