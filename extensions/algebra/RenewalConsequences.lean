import RenewalZero
import IntervalConsequences

/-!
# Implications of existence for B28

Only existence of the indicated solutions is assumed in the statements
below. The numerical inverse certificates and convergence argument supply
these hypotheses outside Lean.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open KitaevLimit Set
noncomputable section

theorem center (hs : HasSolution (6383/50000)) :
    densityE (50000/106383) = 0 :=
  zero_of_solution (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs

theorem center_first {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (hs : HasSolution (6383/50000)) :
    p ≤ 50000/106383 ∧ p < 47/100 := by
  have h : p ≤ 50000/106383 := hp.2 ⟨by norm_num, center hs⟩
  exact ⟨h, h.trans_lt (by norm_num)⟩

def OnInterval : Prop :=
  ∀ e ∈ Icc (6/47 : ℝ) (255321/2000000), HasSolution e

theorem interval_of_solutions (h : OnInterval) : ShortInterval.ZeroInterval := by
  intro α hα
  have ha : 0 < α := by linarith [hα.1]
  have hb : α < 1/2 := by linarith [hα.2]
  have hl : 6/47 ≤ 1/α - 2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ ha]
    linarith [hα.2]
  have hu : 1/α - 2 ≤ 255321/2000000 := by
    rw [sub_le_iff_le_add, div_le_iff₀ ha]
    linarith [hα.1]
  apply zero_of_solution (by linarith : 0 < 1/α - 2) ha hb _ (h _ ⟨hl,hu⟩)
  field_simp
  ring

theorem first_zero {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : OnInterval) : p ≤ 2000000/4255321 ∧ p < 47/100 :=
  ShortInterval.first_zero hp (interval_of_solutions h)

theorem all_sizes (h : OnInterval) {e : ℝ}
    (he : e ∈ Icc (6/47 : ℝ) (255321/2000000)) (n : ℕ) :
    NegativeAt e n ∧ (D e n).det ≠ 0 :=
  ShortInterval.all_sizes (interval_of_solutions h) he n

theorem at_503 (h : OnInterval) :
    NegativeAt (6/47) 502 ∧ (D (6/47) 502).det ≠ 0 :=
  all_sizes h (by norm_num) 502

theorem largest_roots (h : OnInterval) (n : ℕ) :
    255321/2000000 ≤ lastLimit ∧ 255321/2000000 < lastRoot n :=
  ShortInterval.largest_roots (interval_of_solutions h) n

end
end Theory.KitaevCut.Renewal
