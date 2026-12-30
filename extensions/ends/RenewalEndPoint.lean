import RenewalEndOverlap

/-!
# Point results with finite positivity tests

The hypotheses are conditional. They still require the two split
identities, an overlap factorization, symbol data and the residual
and gain witnesses. The positivity tests for the end forms and the
overlap inequality now concern only finite matrices.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

def LinkError (r d : ℝ) (A U Y : Transfer.Symbol) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (p : I → Series) (q : J → Series)
    (E : Matrix I I ℝ) (F : Matrix J J ℝ) (B : Matrix J I ℝ),
    Overlap r d p q E F B ∧ ∀ {j : ℕ} {u : Series}, Short j u → Step u →
      A.act u - U.act (Y.act u) = build q (B *ᵥ takeInner r p u)

def EvenTest (e r : ℝ) (V : Series) (c : Row) (A U Y : Transfer.Symbol) : Prop :=
  ∃ (I J L R : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype L) (_ : Fintype R)
    (a : Side I L) (b : Side J R) (f : Forms I J), Even a b f e r V c A U Y

def OddTestAt (e r : ℝ) (c : Row) (A : Transfer.Symbol) : Prop :=
  ∃ (I J L R : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype L) (_ : Fintype R)
    (a : Side I L) (b : Side J R) (f : Forms I J) (X : Transfer.Symbol) (S : Finset Word),
    X.Decay r ∧ Odd a b f e r c A X S

structure AtRadius (e r : ℝ) (W : Series) (c : Row) (A U : Transfer.Symbol) : Prop where
  low : 0 < c.m
  gap : c.m < c.P
  terms : A.Decay r
  sym : Symmetric r A.act
  flip : Exchanges A.act
  metricTerms : U.Decay r
  metricSym : Symmetric r U.act
  auxiliary : ∃ V Y, Tree.Difference e r c.K W V ∧ Transfer.Symbol.Decay r Y ∧
    LinkError r c.d A U Y ∧ EvenTest e r V c A U Y

variable {e r d C : ℝ} {W u : Series} {A U Y : Transfer.Symbol} {a b : Row}

theorem LinkError.bound (h : LinkError r d A U Y) (hr : 0 ≤ r)
    {j : ℕ} (hu : Short j u) (hs : Step u) :
    AtMost r (d * amp r u) (A.act u - U.act (Y.act u)) := by
  obtain ⟨I,J,i,k,p,q,E,F,B,hb,hf⟩ := h
  rw [hf hu hs]
  exact hb.bound hr (hu.weighted r)

theorem AtRadius.end_test (h : AtRadius e r W a A U) (hr : 0 ≤ r) :
    Tree.End e r W a A U := by
  obtain ⟨V,Y,hd,hy,ho,I,J,L,R,i,j,l,k,x,y,f,hf⟩ := h.auxiliary
  exact ⟨h.low,h.gap,h.terms,h.sym,h.flip,h.metricTerms,h.metricSym,
    hf.window,V,hd,hf.aux hy (ho.bound hr)⟩

theorem OddTestAt.odd (h : OddTestAt e r a A) : Tree.OddAux e r a A := by
  obtain ⟨I,J,L,R,i,j,l,k,x,y,f,X,S,hx,hf⟩ := h
  exact hf.aux hx

def BothAt (e : ℝ) (a b : Row) (W : Series) : Prop :=
  ∃ A U H V : Transfer.Symbol, AtRadius e 1.0125 W a A U ∧ AtRadius e 1.01325 W b H V ∧
    OddTestAt e 1.01325 b H

theorem BothAt.tree (h : BothAt e a b W) : Tree.TestsAt e a b W := by
  obtain ⟨A,U,H,V,h₀,h₁,ho⟩ := h
  exact ⟨A,U,H,V,h₀.end_test (by norm_num),h₁.end_test (by norm_num),ho.odd⟩

def Single (e C : ℝ) (a b : Row) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (M : Machine.Model E),
    M.Seed e 1.01325 ∧ M.Test e 1.01325 C ∧ BothAt e a b M.W

theorem Single.tree (h : Single e C a b) : Tree.Single e C a b := by
  obtain ⟨E,g,s,f,M,h₀,ht,hp⟩ := h
  exact ⟨E,g,s,f,M,h₀,ht,hp.tree⟩

end
end Theory.KitaevCut.Renewal.Ends
