import RenewalFiniteTests

/-!
# Point and interval without length-moment assumptions

Use finite residual data, exponential end series, and form tests on
short inputs. The first moments and all estimates on infinite input
series now follow from the data.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open KitaevLimit Set Galerkin
noncomputable section

def Single (e R : ℝ) (a b : Row) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (M : Machine.Model E),
    M.Seed e 1.01325 ∧ M.Test e 1.01325 R ∧ FiniteTests e a b M.W

theorem Single.machine {e R : ℝ} {a b : Row} (h : Single e R a b) :
    Machine.Single e R a b := by
  obtain ⟨E,g,s,d,M,h0,ht,hf⟩ := h
  exact ⟨E,g,s,d,M,h0,ht,hf.tests (h0.contract.margin (by norm_num))⟩

def Line (e l u A B : ℝ) (a b : Row) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (M : Machine.Model E)
    (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (N : Machine.Model F),
    Machine.Segment M N e 1.01325 l u A B ∧
      ∀ p ∈ Icc l u, FiniteTests p a b (M.W+(p-e) • N.W)

theorem Line.machine {e l u A B : ℝ} {a b : Row} (h : Line e l u A B a b) :
    Machine.Line e l u A B a b := by
  obtain ⟨E,g,s,d,M,F,g',s',d',N,hs,ht⟩ := h
  have hr : (1:ℝ) < 1.01325 := by norm_num
  have hm : Margin 1.01325 M.W := hs.center.contract.margin hr
  have hn : Margin 1.01325 N.W := hs.direction.contract.margin hr
  exact ⟨E,g,s,d,M,F,g',s',d',N,hs,fun p hp => (ht p hp).tests (hm.line hn hr _)⟩

def Point : Prop := Single (6383/50000) 0.0000000109 (low 0) (high 0)

theorem point_zero (h : Point) : densityE (50000/106383) = 0 :=
  Machine.point_zero (Single.machine h)

def Family : Prop :=
  Line (6383/50000) (6/47) (255321/2000000) 0.000000008 0.002
    (low width) (high width)

theorem zero (h : Family) : ShortInterval.ZeroInterval :=
  Machine.zero (Line.machine h)

theorem first_zero {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : Family) : p ≤ 2000000/4255321 ∧ p < 47/100 :=
  Machine.first_zero hp (Line.machine h)

theorem all_sizes (h : Family) {e : ℝ} (he : e ∈ Icc (6/47 : ℝ) (255321/2000000)) (n : ℕ) :
    NegativeAt e n ∧ (D e n).det ≠ 0 :=
  Machine.all_sizes (Line.machine h) he n

theorem sites_503 (h : Family) :
    NegativeAt (6/47) 502 ∧ (D (6/47) 502).det ≠ 0 :=
  Machine.sites_503 (Line.machine h)

theorem largest (h : Family) (n : ℕ) :
    255321/2000000 ≤ lastLimit ∧ 255321/2000000 < lastRoot n :=
  Machine.largest (Line.machine h) n

end
end Theory.KitaevCut.Renewal.Transfer
