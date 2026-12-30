import RenewalSegment

/-!
# Reducing the zero interval to matrix and derivative tests

The derivative data are the two tests from the Galerkin argument.
The point uses one residual matrix. The interval uses four, independent
of the number of interior parameters and the length of the chain.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Machine
open KitaevLimit Set Galerkin
noncomputable section

def Tests (p : ℝ) (a b : Row) (V : Series) :=
  ∃ (Φ Ψ : Series → Series), Endpoint p 1.0125 V a Φ ∧ Upper p 1.01325 V b Ψ

def Single (e R : ℝ) (a b : Row) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (M : Model E),
    M.Seed e 1.01325 ∧ M.Test e 1.01325 R ∧ Tests e a b M.W

theorem Single.forms {e R : ℝ} {a b : Row} (h : Single e R a b) : Forms e R a b := by
  obtain ⟨E,g,s,d,M,h0,ht,Φ,Ψ,hl,hu⟩ := h
  exact ⟨M.W,Φ,Ψ,h0.even,h0.empty,h0.contract.weighted,ht.bound (by norm_num),hl,hu⟩

def Line (e l u A B : ℝ) (a b : Row) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (M : Model E)
    (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (N : Model F),
    Segment M N e 1.01325 l u A B ∧
      ∀ p ∈ Icc l u, Tests p a b (M.W+(p-e) • N.W)

theorem Line.forms {e l u A B C p : ℝ} {a b : Row} (h : Line e l u A B a b)
    (hw : l < u) (hc : A+(A+B)/(4*1000*1001) ≤ C) (hp : p ∈ Icc l u) :
    Forms p C a b := by
  obtain ⟨E,g,s,d,M,F,g',s',d',N,hs,ht⟩ := h
  obtain ⟨Φ,Ψ,hl,hu⟩ := ht p hp
  exact ⟨_,Φ,Ψ,hs.even _,hs.empty _,hs.weighted (by norm_num) _,
    hs.error (by norm_num) hw hc hp,hl,hu⟩

def Point : Prop := Single (6383/50000) 0.0000000109 (low 0) (high 0)

theorem point_zero (h : Point) : densityE (50000/106383) = 0 :=
  Galerkin.point_zero (Single.forms h)

def Family : Prop :=
  Line (6383/50000) (6/47) (255321/2000000) 0.000000008 0.002
    (low width) (high width)

theorem Family.forms (h : Family) : Galerkin.Family := by
  intro p hp
  exact Line.forms h (by norm_num) (by norm_num) hp

theorem zero (h : Family) : ShortInterval.ZeroInterval :=
  Galerkin.zero h.forms

theorem first_zero {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : Family) : p ≤ 2000000/4255321 ∧ p < 47/100 :=
  Galerkin.first_zero hp h.forms

theorem all_sizes (h : Family) {e : ℝ} (he : e ∈ Icc (6/47 : ℝ) (255321/2000000)) (n : ℕ) :
    NegativeAt e n ∧ (D e n).det ≠ 0 :=
  Galerkin.all_sizes h.forms he n

theorem sites_503 (h : Family) :
    NegativeAt (6/47) 502 ∧ (D (6/47) 502).det ≠ 0 :=
  Galerkin.sites_503 h.forms

theorem largest (h : Family) (n : ℕ) :
    255321/2000000 ≤ lastLimit ∧ 255321/2000000 < lastRoot n :=
  Galerkin.largest h.forms n

end
end Theory.KitaevCut.Renewal.Machine
