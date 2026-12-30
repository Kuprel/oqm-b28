import InsetReaderBasis
import InsetPoint
import InsetWindowPoint
import InsetJointProducts

/-!
# Local end data at the radii used in the two point calculations

The local tests on the finite models are hypotheses. The product bound
is proved on the entire smaller annulus. The conclusion includes all
cut signs without any cutoff in the number of sites.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Ends.Automata
open Galerkin KitaevLimit Set
noncomputable section

def Local (e C : ℝ) (a b : Row) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (M : Machine.Model E),
    M.Seed e 1.0125 ∧ M.Test e 1.0125 C ∧
      VerifiedAt e 1.01175 a M.W false ∧ VerifiedAt e 1.0125 b M.W true

theorem Local.sound {e C : ℝ} {a b : Row} (hc : Local e C a b) :
    Tree.Single e C a b := by
  obtain ⟨E,g,u,d,M,h₀,h₁,ha,hb⟩ := hc
  obtain ⟨A,U,hA,_⟩ := ha.sound.sound (by norm_num)
  obtain ⟨B,V,hB,ho⟩ := hb.sound.sound (by norm_num)
  exact Ends.Single.tree ⟨E,g,u,d,M,h₀,h₁,A,U,B,V,hA,hB,ho rfl⟩

def First : Prop :=
  Local (647/5000) 0.0000000063 Inset.Point.low Inset.Point.high

def Second : Prop :=
  Local (12943/100000) 0.00000000470 WindowPoint.low WindowPoint.high

theorem First.tests (h : First) : Inset.Point.Tests := ⟨Local.sound h,Joint.earlier_point⟩

theorem Second.tests (h : Second) : WindowPoint.Tests := ⟨Local.sound h,Joint.window⟩

theorem First.result (h : First) :
    densityE (5000/10647) = 0 ∧
    ∀ n, NegativeAt (647/5000) n ∧ (D (647/5000) n).det ≠ 0 :=
  ⟨Inset.Point.zero h.tests,Inset.Point.all_sizes h.tests⟩

theorem Second.result (h : Second) :
    densityE (100000/212943) = 0 ∧
    ∀ n, NegativeAt (12943/100000) n ∧ (D (12943/100000) n).det ≠ 0 :=
  ⟨WindowPoint.zero h.tests,WindowPoint.all_sizes h.tests⟩

theorem Second.sites_503 (h : Second) :
    NegativeAt (12943/100000) 502 ∧ (D (12943/100000) 502).det ≠ 0 :=
  h.result.2 502

theorem Second.first_zero {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : Second) : p ≤ 100000/212943 ∧ p < 0.46961 :=
  WindowPoint.first_zero hp h.tests

end
end Theory.KitaevCut.Inset.Ends.Automata
