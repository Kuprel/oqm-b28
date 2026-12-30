import InsetThirdsForms

/-!
# A conditional upper bound of 5000/10647

The top solve uses norm bound 600 at radius 1.0125. All further
solves use bound 845 down to radius 1.01175.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Point
open KitaevLimit Galerkin Set
noncomputable section

def low : Row :=
  ⟨0.428,1.532,0.05,0.000364,0.005*0.428,0.00011+0.000115⟩

def high : Row :=
  ⟨0.439375,1.494,0.05,0.000511,0.00673*0.439375,0.00016+0.000165⟩

def Tests : Prop :=
  Tree.Single (647/5000) 0.0000000063 low high ∧
  Newton.SplitBounds (647/5000) 2.415

theorem budget :
    Thirds.Budget (647/5000) 0.0000000063 low high 845 600 2.415 := by
  constructor
  all_goals try norm_num
  all_goals constructor <;> norm_num [low, high, Row.cost, Row.mu]

theorem solution (h : Tests) : HasSolution (647/5000) := budget.solution h.1 h.2

theorem zero (h : Tests) : densityE (5000/10647) = 0 := by
  rw [show (5000/10647:ℝ) = 1/(2+647/5000) by norm_num]
  exact budget.zero h.1 h.2

theorem first_zero {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : Tests) : p ≤ 5000/10647 ∧ p < 0.46962 := by
  have bound : p ≤ 5000/10647 := hp.2 ⟨by norm_num, zero h⟩
  exact ⟨bound,bound.trans_lt (by norm_num)⟩

theorem all_sizes (h : Tests) (n : ℕ) :
    NegativeAt (647/5000) n ∧ (D (647/5000) n).det ≠ 0 :=
  budget.cuts h.1 h.2 n

theorem sites_503 (h : Tests) :
    NegativeAt (647/5000) 502 ∧ (D (647/5000) 502).det ≠ 0 :=
  all_sizes h 502

theorem largest (h : Tests) (n : ℕ) :
    647/5000 ≤ lastLimit ∧ 647/5000 < lastRoot n := budget.largest h.1 h.2 n

end
end Theory.KitaevCut.Inset.Point
