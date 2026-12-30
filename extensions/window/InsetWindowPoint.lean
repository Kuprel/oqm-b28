import InsetWindow

/-!
# A conditional upper bound of 100000/212943

The top solve uses norm bound 739 at radius 1.0125. All further
solves use bound 997 down to radius 1.01175.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.WindowPoint
open KitaevLimit Galerkin Set
noncomputable section

def low : Row :=
  ⟨0.428,1.532,0.05,0.000302,0.00455*0.428,0.000110+0.000116⟩

def high : Row :=
  ⟨0.439375,1.494,0.05,0.000425,0.0058*0.439375,0.000164+0.000170⟩

def Tests : Prop :=
  Tree.Single (12943/100000) 0.00000000470 low high ∧
  Newton.SplitBounds (12943/100000) 2.415

theorem budget :
    Window.Budget (12943/100000) 0.00000000470 low high 997 739 2.415 := by
  constructor
  all_goals try norm_num
  all_goals constructor <;> norm_num [low, high, Row.cost, Row.mu]

theorem solution (h : Tests) : HasSolution (12943/100000) := budget.solution h.1 h.2

theorem zero (h : Tests) : densityE (100000/212943) = 0 := by
  rw [show (100000/212943:ℝ) = 1/(2+12943/100000) by norm_num]
  exact budget.zero h.1 h.2

theorem first_zero {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : Tests) : p ≤ 100000/212943 ∧ p < 0.46961 := by
  have bound : p ≤ 100000/212943 := hp.2 ⟨by norm_num, zero h⟩
  exact ⟨bound,bound.trans_lt (by norm_num)⟩

theorem all_sizes (h : Tests) (n : ℕ) :
    NegativeAt (12943/100000) n ∧ (D (12943/100000) n).det ≠ 0 :=
  budget.cuts h.1 h.2 n

theorem sites_503 (h : Tests) :
    NegativeAt (12943/100000) 502 ∧ (D (12943/100000) 502).det ≠ 0 :=
  all_sizes h 502

theorem largest (h : Tests) (n : ℕ) :
    12943/100000 ≤ lastLimit ∧ 12943/100000 < lastRoot n := budget.largest h.1 h.2 n

end
end Theory.KitaevCut.Inset.WindowPoint
