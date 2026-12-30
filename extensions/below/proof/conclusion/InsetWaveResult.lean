import InsetWaveEndpoints

/-!
# An all-length Lean upper bound strictly below 0.47

All finite computations enter through checked theorems. The density
identity is at a single explicit coupling. The least zero bound uses
compactness and does not require connectedness of the zero set.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.StrictPoint
open Set Machine Machine.Iron KitaevLimit Galerkin
noncomputable section

theorem solution : HasSolution (12766/100000) :=
  Rotor.realization.solution

theorem density_zero : densityE (50000/106383) = 0 :=
  Rotor.realization.zero

theorem zero_energy : bulk (12766/100000) = 0 :=
  Rotor.realization.bulk_zero

theorem all_lengths (n : ℕ) :
    NegativeAt (12766/100000) n ∧ (D (12766/100000) n).det ≠ 0 :=
  Rotor.realization.cuts n

theorem from_503_sites (n : ℕ) (_ : 502 ≤ n) :
    NegativeAt (12766/100000) n ∧ (D (12766/100000) n).det ≠ 0 :=
  all_lengths n

theorem root_bounds (n : ℕ) :
    12766/100000 ≤ lastLimit ∧ 12766/100000 < lastRoot n :=
  Rotor.realization.largest n

theorem first_zero_bound {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    p ≤ 50000/106383 ∧ p < 47/100 :=
  Rotor.realization.bound hp

theorem below_047 :
    ∃ p : ℝ, IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p ∧
      p ≤ 50000/106383 ∧ (50000/106383:ℝ) < 47/100 ∧ p < 47/100 ∧
      ∀ a : ℝ, 0 ≤ a → a < p → 0 < densityE a := by
  obtain ⟨p,hp,h⟩ := KitaevLimit.least_zero
  obtain ⟨hb,hl⟩ := first_zero_bound hp
  exact ⟨p,hp,hb,by norm_num,hl,h⟩

end
end Theory.KitaevCut.Inset.StrictPoint
