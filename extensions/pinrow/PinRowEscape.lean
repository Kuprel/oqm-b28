import PinRowDensity

/-!
# A second transition forces large comparison failures
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PinRow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open UnsolvedTargets.Kitaev

theorem obstruction (hl : rootLimit ≠ lastLimit) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, ∀ K : ℝ, 1 ≤ K → K^2 < d*((n:ℝ)+1) →
      ∀ᶠ k in atTop, ¬ Rule n (2*k) K := by
  have lt := lt_of_le_of_ne rootLimit_le_lastLimit hl
  obtain ⟨m,hm⟩ := (firstRoot_tendsto.eventually (gt_mem_nhds lt)).exists
  have hr := (firstRoot_least m).1
  have hb := bulk_pos_of_root hr.1 hr.2
  let t := firstRoot m
  have ht : 0 < t := hr.1
  have hc : 0 < 5*(1/(2+t))^2 := by positivity
  refine ⟨bulk t / (5*(1/(2+t))^2), div_pos hb hc, ?_⟩
  intro n K hk hq
  by_contra h
  have hv : Valid n K := ⟨hk, h⟩
  have h' := density_bound ht hm lastLimit_zero hv
  rw [div_mul_eq_mul_div] at hq
  linarith only [(lt_div_iff₀ hc).mp hq,h']

theorem single_of_loss
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∀ d : ℝ, 0 < d → ∃ n : ℕ, ∃ K : ℝ, Valid n K ∧ K^2 < d*((n:ℝ)+1)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply (single_iff_limits hp).mpr
  by_contra hne
  obtain ⟨d,hd,hd'⟩ := obstruction hne
  obtain ⟨n,K,hk,hq⟩ := h d hd
  exact hk.2 (hd' n K hk.1 hq)

theorem single_of_constant
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∃ᶠ n in atTop, Valid n K) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_loss hp
  intro d hd
  obtain ⟨m,hm⟩ := exists_nat_gt (K^2/d)
  obtain ⟨n,hn,hne⟩ := (h.and_eventually (eventually_ge_atTop m)).exists
  have hgt : K^2/d < (n:ℝ) + 1 :=
    hm.trans (by exact_mod_cast Nat.lt_succ_of_le hne)
  exact ⟨n,K,hn,by linarith only [(div_lt_iff₀ hd).mp hgt]⟩

end
end Theory.KitaevCut.PinRow
