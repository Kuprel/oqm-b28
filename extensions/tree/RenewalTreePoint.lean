import RenewalAuxiliary
import RenewalStrong

/-!
# Two point certificates with local gain tests

The remaining analytic inputs include the parities, symmetry, overlap,
window and two quadratic inequalities. The finite models now supply
the perturbation estimates for both endpoints.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Tree
open KitaevLimit Galerkin Set
noncomputable section

def Single (e R : ℝ) (a b : Row) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (M : Machine.Model E),
    M.Seed e 1.01325 ∧ M.Test e 1.01325 R ∧ TestsAt e a b M.W

theorem Single.transfer {e R : ℝ} {a b : Row} (h : Single e R a b) (he : e ∈ Icc (0:ℝ) 1) :
    Transfer.Single e R a b := by
  obtain ⟨E,g,s,d,M,h0,ht,hf⟩ := h
  exact ⟨E,g,s,d,M,h0,ht,hf.finite he (h0.contract.margin (by norm_num))⟩

def Center : Prop := Single (6383/50000) 0.0000000109 (low 0) (high 0)

theorem center_zero (h : Center) : densityE (50000/106383) = 0 :=
  Transfer.point_zero (Single.transfer h (by norm_num))

def Point : Prop := Single (41/320) 0.0000000119 Strong.low Strong.high

theorem Point.strong (h : Point) : Strong.Point := Single.transfer h (by norm_num)

theorem zero (h : Point) : densityE (320/681) = 0 := Strong.zero h.strong

theorem first_zero {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : Point) : p ≤ 320/681 ∧ p < 4699/10000 :=
  Strong.first_zero hp h.strong

theorem all_sizes (h : Point) (n : ℕ) :
    NegativeAt (41/320) n ∧ (D (41/320) n).det ≠ 0 :=
  Strong.all_sizes h.strong n

theorem sites_503 (h : Point) :
    NegativeAt (41/320) 502 ∧ (D (41/320) 502).det ≠ 0 :=
  all_sizes h 502

theorem largest (h : Point) (n : ℕ) :
    41/320 ≤ lastLimit ∧ 41/320 < lastRoot n :=
  Strong.largest h.strong n

end
end Theory.KitaevCut.Renewal.Tree
