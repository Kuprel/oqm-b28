import ResetBulk

/-!
# A two-vector comparison sufficient for a single transition
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

variable (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
  (hpos : 0 < p)
include hp hpos

theorem single_iff_small :
    (∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) ↔
      ∀ b ∈ Ioo p (1/2 : ℝ), Small p b := by
  constructor
  · intro ok b hb
    exact (small_iff ⟨hpos,hb.1.trans hb.2⟩ ⟨hpos.trans hb.1,hb.2⟩ hb.1 hp.1.2).mpr
      (ok _ (Ioo_subset_Icc_self hb))
  · intro test a ha
    rcases ha.1.eq_or_lt with he|hl
    · exact he ▸ hp.1.2
    rcases ha.2.eq_or_lt with he|hr
    · rw [he];exact density_half
    exact (small_iff ⟨hpos,hl.trans hr⟩ ⟨hpos.trans hl,hr⟩ hl hp.1.2).mp
      (test a ⟨hl,hr⟩)

theorem single_of_modes
    (test : ∀ α β : ℝ, 0 < α → α < β → β < 1/2 →
      ∃ᶠ n in atTop, ∃ u v : Vec n, Mode α u ∧ Mode β v ∧ pair u v ≤ mean u * mean v) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply (single_iff_small hp hpos).mpr
  intro b hb ε hε
  refine (test p b hpos hb.1 hb.2).mono ?_
  rintro n ⟨u,v,hu,hv,hle⟩
  exact ⟨u,v,hu,hv,hle.trans (le_add_of_nonneg_right hε.le)⟩

theorem single_of_overlap
    (test : ∀ α β : ℝ, 0 < α → α < β → β < 1/2 →
      ∃ᶠ n in atTop, ∃ u v : Vec n, Mode α u ∧ Mode β v ∧
        2 * (∑ j : Fin (n+3), part j u ⬝ᵥ part j v) ≤
          mean u * mean v * (size n * (u ⬝ᵥ v))) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_modes hp hpos
  intro α β hα hab hβ
  refine (test α β hα hab hβ).mono ?_
  rintro n ⟨u,v,hu,hv,h⟩
  refine ⟨u,v,hu,hv,?_⟩
  rw [pair_projections,div_le_iff₀ (mul_pos (size_pos _) (dot_pos hu.1 hv.1))]
  exact h

end
end Theory.KitaevPauli.Ring.Reset
