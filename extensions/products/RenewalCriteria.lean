import RenewalRunNorm

/-!
# A criterion using just the residual and linearized equation

The quadratic estimates are theorems throughout the parameter range.
The remaining hypotheses concern the approximate solution and the
two endpoint bounds on its derivative.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Storage
open Set Newton KitaevLimit
noncomputable section

/-- A normalized series, a small residual, and two estimates on its derivative. -/
def Witness (e M N R : ℝ) : Prop :=
  ∃ V : Series, grade V = V ∧ V [] = e/2 ∧ Weighted 1.01325 V ∧
    AtMost 1.01325 R (G e V) ∧ Lower e 1.0125 M V ∧ Lower e 1.01325 N V ∧
    SolvesAt e 1.01325 N V

theorem estimates {e M N R : ℝ} (he : e ∈ Icc (0:ℝ) (41/320))
    (h : Witness e M N R) : Estimates e M N 3.12 R := by
  obtain ⟨V,hp,h0,hv,hr,ha,hb,hs⟩ := h
  exact ⟨V,hp,h0,hv,hr,ha,hb,hs,split_bounds he⟩

theorem point_zero (h : Witness (6383/50000) 700 350 0.0000000109) :
    densityE (50000/106383) = 0 :=
  center_zero (estimates (by norm_num) h)

def Family : Prop :=
  ∀ e ∈ Icc (6/47 : ℝ) (255321/2000000), Witness e 780 360 0.00000000956

theorem interval_estimates (h : Family) : IntervalEstimates := by
  intro e he
  apply estimates _ (h e he)
  constructor <;> linarith [he.1,he.2]

theorem zero (h : Family) : ShortInterval.ZeroInterval :=
  zero_interval (interval_estimates h)

theorem first_zero {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : Family) : p ≤ 2000000/4255321 ∧ p < 47/100 :=
  Newton.first hp (interval_estimates h)

theorem all_sizes (h : Family) {e : ℝ} (he : e ∈ Icc (6/47 : ℝ) (255321/2000000)) (n : ℕ) :
    NegativeAt e n ∧ (D e n).det ≠ 0 :=
  Newton.cut (interval_estimates h) he n

theorem sites_503 (h : Family) :
    NegativeAt (6/47) 502 ∧ (D (6/47) 502).det ≠ 0 :=
  Newton.sites_503 (interval_estimates h)

theorem largest (h : Family) (n : ℕ) :
    255321/2000000 ≤ lastLimit ∧ 255321/2000000 < lastRoot n :=
  Newton.last (interval_estimates h) n

end
end Theory.KitaevCut.Renewal.Storage
