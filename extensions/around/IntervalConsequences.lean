import Kitaev.Cut.Extremes

/-!
Consequences of the zero-density interval. The analytic and arithmetic proof
of the hypothesis is in around.pdf and strict.pdf. This file checks the
implications for the first zero, the cut signs and the largest roots.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.ShortInterval
open Set KitaevLimit
noncomputable section

def ZeroInterval : Prop :=
  ∀ α ∈ Icc (2000000/4255321 : ℝ) (47/100), densityE α = 0

theorem first_zero {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (hz : ZeroInterval) :
    p ≤ 2000000/4255321 ∧ p < 47/100 := by
  have h : p ≤ 2000000/4255321 := hp.2 ⟨by norm_num, hz _ (by norm_num)⟩
  exact ⟨h, h.trans_lt (by norm_num)⟩

theorem to_bulk (hz : ZeroInterval) {ε : ℝ}
    (hε : ε ∈ Icc (6/47 : ℝ) (255321/2000000)) :
    bulk ε = 0 := by
  have h : 0 < 2 + ε := by linarith [hε.1]
  apply hz
  exact ⟨(le_div_iff₀ h).mpr (by linarith [hε.2]),
    (div_le_iff₀ h).mpr (by linarith [hε.1])⟩

theorem all_sizes (hz : ZeroInterval) {ε : ℝ}
    (hε : ε ∈ Icc (6/47 : ℝ) (255321/2000000)) (n : ℕ) :
    NegativeAt ε n ∧ (D ε n).det ≠ 0 := by
  have h := negative_of_zero (by linarith [hε.1]) (to_bulk hz hε) n
  exact ⟨h, h.regular⟩

theorem at_047 (hz : ZeroInterval) (n : ℕ) :
    NegativeAt (6/47) n ∧ (D (6/47) n).det ≠ 0 :=
  all_sizes hz (by norm_num) n

theorem at_503 (hz : ZeroInterval) :
    NegativeAt (6/47) 502 ∧ (D (6/47) 502).det ≠ 0 :=
  at_047 hz 502

theorem largest_roots (hz : ZeroInterval) (n : ℕ) :
    255321/2000000 ≤ lastLimit ∧ 255321/2000000 < lastRoot n := by
  have h : 255321/2000000 ≤ lastLimit :=
    le_lastLimit_of_zero (by norm_num) (to_bulk hz (by norm_num))
  exact ⟨h, h.trans_lt (lastLimit_lt n)⟩

end
end Theory.KitaevCut.ShortInterval

#print axioms Theory.KitaevCut.ShortInterval.first_zero
#print axioms Theory.KitaevCut.ShortInterval.to_bulk
#print axioms Theory.KitaevCut.ShortInterval.all_sizes
#print axioms Theory.KitaevCut.ShortInterval.at_047
#print axioms Theory.KitaevCut.ShortInterval.at_503
#print axioms Theory.KitaevCut.ShortInterval.largest_roots
