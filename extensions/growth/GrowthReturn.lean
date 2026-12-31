import GrowthDensity

/-!
# Positive energy beyond the first zero forces long runs on every large grid
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Growth
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Probe Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

theorem run_of_positive (hp : FirstZero p) (hl : 11/24 ≤ p)
    (ha : α ∈ Ioo p (1/2:ℝ)) (hd : 4 ≤ d) (hg : 1 ≤ d*(α-p))
    (hx : 4 ≤ d*(1-2*α)) (he : 1 < 4*(d:ℝ)*(1-2*α)*densityE α) (hm : 8*d ≤ m) :
    ¬ Calm m d ∧ ∃ i, Run m d i := by
  have hh : ¬ Calm m d := by
    intro h
    have hm0 : 0 < m := by omega
    have hw : widthHalf m ≤ α-p := by
      rw [widthHalf,div_le_iff₀ (by positivity)]
      have hw' : (d:ℝ) ≤ 48*m := by exact_mod_cast (show d ≤ 48*m by omega)
      rw [mul_comm (α-p)]
      exact hg.trans (mul_le_mul_of_nonneg_right hw' (sub_nonneg.mpr ha.1.le))
    have hi : sample m (extent m) ≤ α := by linarith only [extent_ceiling hp hl hm0,hw]
    exact he.not_ge (h.density hm ⟨hl.trans ha.1.le,ha.2⟩ hx hi)
  exact ⟨hh,runs hd hm hh⟩

theorem return_runs (hp : FirstZero p) (hl : 11/24 ≤ p) (h : ¬ PathGap.Interval p) :
    ∃ d : ℕ, 4 ≤ d ∧ ∀ m ≥ 8*d, ¬ Calm m d ∧ ∃ i, Run m d i := by
  unfold PathGap.Interval at h
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  have ha0 : p < a := ha.1.lt_of_ne (fun he => hn (he ▸ hp.1.2))
  have ha1 : a < 1/2 := ha.2.lt_of_ne (fun he => hn (he.symm ▸ density_half))
  have he := (density_nonneg (window_mem ⟨hl.trans ha.1,ha.2⟩)).lt_of_ne (Ne.symm hn)
  have hg : 0 < a-p := sub_pos.mpr ha0
  have hx : 0 < 1-2*a := by linarith only [ha1]
  obtain ⟨d,hd⟩ := exists_nat_gt
    (max (max (4:ℝ) (1/(a-p))) (max (4/(1-2*a)) (1/(4*(1-2*a)*densityE a))))
  rw [max_lt_iff,max_lt_iff,max_lt_iff,div_lt_iff₀ hg,div_lt_iff₀ hx,
    div_lt_iff₀ (by positivity : 0 < 4*(1-2*a)*densityE a)] at hd
  have hd0 : 4 ≤ d := by exact_mod_cast hd.1.1.le
  refine ⟨d,hd0,fun m hm => run_of_positive hp hl ⟨ha0,ha1⟩ hd0 hd.1.2.le hd.2.1.le ?_ hm⟩
  linarith only [hd.2.2]

theorem ratio_criterion (hp : FirstZero p) (hl : 11/24 ≤ p) :
    PathGap.Interval p ↔ ∀ d : ℕ, 4 ≤ d → ∃ m ≥ 8*d, Calm m d := by
  constructor
  · intro h d hd
    obtain ⟨K,hK⟩ := eventually_calm hp hl h hd
    exact ⟨max K (8*d),le_max_right _ _,(hK _ (le_max_left _ _)).1⟩
  · intro h
    by_contra hv
    obtain ⟨d,hd,ht⟩ := return_runs hp hl hv
    obtain ⟨m,hm,hh⟩ := h d hd
    exact (ht m hm).1 hh

theorem block_criterion (hp : FirstZero p) (hl : 11/24 ≤ p) :
    PathGap.Interval p ↔ ∀ d : ℕ, 4 ≤ d → ∃ m ≥ 8*d, ∀ i, ¬ Run m d i := by
  constructor
  · intro h d hd
    obtain ⟨K,hK⟩ := eventually_calm hp hl h hd
    exact ⟨max K (8*d),le_max_right _ _,(hK _ (le_max_left _ _)).2⟩
  · intro h
    by_contra hv
    obtain ⟨d,hd,ht⟩ := return_runs hp hl hv
    obtain ⟨m,hm,hh⟩ := h d hd
    obtain ⟨i,hi⟩ := (ht m hm).2
    exact hh i hi

end
end Theory.KitaevPauli.Ring.Growth
