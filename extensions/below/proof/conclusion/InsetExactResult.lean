import InsetExactPoint

/-!
# Final use of the two realization identities
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
namespace Theory.KitaevCut.Inset.StrictPoint
open Set Machine Machine.Iron Machine.Iron.Fields KitaevLimit Galerkin
noncomputable section

structure Displays : Prop where
  low : cfg0.Display 1.01175 StrictPoint.low StrictGain.V0
  high : cfg1.Display 1.0125 StrictPoint.high StrictGain.V1

theorem Displays.solution (h : Displays) : HasSolution (12766/100000) := by
  refine Machine.Odd.at_point (M := Guard.Strict.machine)
    (A := cfg0.model.action 1.01175) (U := cfg0.model.right 1.01175)
    (H := cfg1.model.action 1.0125) (V := cfg1.model.right 1.0125)
    budget Guard.Strict.seeded StrictStorage.tested.wider ?_ ?_ Setting.high_odd splits
  · rw [Guard.Strict.series]
    exact known0.endpoint tests0 Setting.low_link (by norm_num [StrictPoint.low])
      (by norm_num) h.low StrictGain.at_lower
  · rw [Guard.Strict.series]
    exact known1.endpoint tests1 Setting.high_link (by norm_num [StrictPoint.high])
      (by norm_num) h.high StrictGain.at_upper

theorem Displays.zero (h : Displays) : densityE (50000/106383) = 0 := by
  apply zero_of_solution (by norm_num : (0:ℝ) < 12766/100000) (by norm_num) _ _ h.solution
  · norm_num
  · norm_num

theorem Displays.bulk_zero (h : Displays) : bulk (12766/100000) = 0 := by
  rw [bulk,show (1/(2+12766/100000):ℝ) = 50000/106383 by norm_num]
  exact h.zero

theorem Displays.cuts (h : Displays) (n : ℕ) :
    NegativeAt (12766/100000) n ∧ (D (12766/100000) n).det ≠ 0 := by
  have ha := negative_of_zero budget.pos h.bulk_zero n
  exact ⟨ha,ha.regular⟩

theorem Displays.largest (h : Displays) (n : ℕ) :
    12766/100000 ≤ lastLimit ∧ 12766/100000 < lastRoot n := by
  have hh := le_lastLimit_of_zero budget.pos h.bulk_zero
  exact ⟨hh,hh.trans_lt (lastLimit_lt n)⟩

theorem Displays.bound (h : Displays) {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    p ≤ 50000/106383 ∧ p < 47/100 := by
  have hh : p ≤ 50000/106383 := hp.2 ⟨by norm_num,h.zero⟩
  exact ⟨hh,hh.trans_lt (by norm_num)⟩

end
end Theory.KitaevCut.Inset.StrictPoint
