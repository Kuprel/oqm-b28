import RenewalPairLimit

/-!
# Only finite-input tests for the two-ended operators

A finite linear combination of end substitutions gives both the
multiplier and the positive metric. Provided the defining series
have a margin of convergence, all first moments and all extensions
from short inputs follow from the preceding results.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open Galerkin
noncomputable section

variable {e r m P : ℝ} {a : Row} {A U : Symbol} {F : Series → Series} {W : Series}

theorem Regular.multiplier (h : Regular r F) (hr : 1 < r)
    (hs : Symmetric r F) (he : Exchanges F) : Multiplier r F := by
  refine ⟨⟨fun hu hv => LinearOn.add h.linear hu hv,?_,fun hu => h.step hr he hu⟩,
    fun hu => h.stay hr hu,fun hu hv => h.sym hr hs hu hv⟩
  intro t u hu
  have h0 := (AtMost.zero r (le_refl (0:ℝ))).weighted
  have hx := h.linear (-t) h0 hu
  rw [LinearOn.zero h.linear] at hx
  simpa using hx

theorem Regular.metric (h : Regular r F) (hr : 1 < r)
    (hs : Symmetric r F) (hw : Window r m P F) : Metric r m P F :=
  ⟨fun hu => h.stay hr hu,fun hu hv => h.sym hr hs hu hv,
    fun hu => (h.window hr hw hu).1,fun hu => (h.window hr hw hu).2⟩

structure Boundary (e r : ℝ) (W : Series) (a : Row) (A U : Symbol) : Prop where
  low : 0 < a.m
  gap : a.m < a.P
  terms : A.Decay r
  sym : Symmetric r A.act
  flip : Exchanges A.act
  metricTerms : U.Decay r
  metricSym : Symmetric r U.act
  window : Window r a.m a.P U.act
  form : EvenForm e r W a A.act U.act

theorem Boundary.endpoint (h : Boundary e r W a A U) (hr : 1 < r) (hw : Margin r W) :
    Endpoint e r W a A.act :=
  ⟨h.low,h.gap,(Symbol.regular h.terms hr).multiplier hr h.sym h.flip,hw.changes hr e,
    U.act,(Symbol.regular h.metricTerms hr).metric hr h.metricSym h.window,h.form⟩

theorem Boundary.upper (h : Boundary e r W a A U) (hr : 1 < r) (hw : Margin r W)
    (ho : ∃ B, 0 ≤ B ∧ OddTest e r B a A.act) :
    Upper e r W a A.act :=
  ⟨h.endpoint hr hw,(Symbol.regular h.terms hr).moment hr,ho⟩

def FiniteTests (e : ℝ) (a b : Row) (W : Series) :=
  ∃ A U H V : Symbol, Boundary e 1.0125 W a A U ∧ Boundary e 1.01325 W b H V ∧
    ∃ B, 0 ≤ B ∧ OddTest e 1.01325 B b H.act

theorem FiniteTests.tests {b : Row} (h : FiniteTests e a b W)
    (hw : Margin 1.01325 W) : Machine.Tests e a b W := by
  obtain ⟨A,U,H,V,ha,hb,ho⟩ := h
  exact ⟨A.act,H.act,ha.endpoint (by norm_num) (hw.below (by norm_num)),
    hb.upper (by norm_num) hw ho⟩

end
end Theory.KitaevCut.Renewal.Transfer
