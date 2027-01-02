import BulkDrop

/-! At arbitrarily low density, a bound on a two-site expectation at rational couplings suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Bulk
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Surface _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
variable {a b r K : ℝ}

theorem small_return (ha : 0 < a) (hab : a < b) (hb : b ≤ 1/2)
    (hz : densityE a = 0) (he : 0 < densityE b) (hK : 0 ≤ K) (hr : 0 < r) :
    ∃ u v : ℝ, a < u ∧ u < v ∧ v ≤ b ∧
      ∀ y ∈ Ioo u v, 0 < densityE y ∧ densityE y < r ∧
        field y < -(K * weight y) := by
  let s := min r (densityE b)
  have hs : 0 < s := lt_min hr he
  let T := Icc a b ∩ densityE ⁻¹' Ici s
  have hc : IsCompact T := by
    have hd := density_continuous.mono (Icc_subset_Icc ha.le hb)
    exact isCompact_Icc.of_isClosed_subset
      (hd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨c,hc⟩ := hc.exists_isLeast ⟨b,right_mem_Icc.mpr hab.le,min_le_right r (densityE b)⟩
  obtain ⟨⟨hac,hcb⟩,hc'⟩ := hc.1
  have hp := hs.trans_le (show s ≤ densityE c from hc')
  have hl := hac.lt_of_ne fun h => hp.ne' (h ▸ hz)
  obtain ⟨u,v,h1,h2,h3,h4⟩ := loss_interval ha hl (hcb.trans hb) hz hp hK
  refine ⟨u,v,h1,h2,h3.trans hcb,fun y hy => ⟨(h4 y hy).1,?_,(h4 y hy).2⟩⟩
  by_contra! h
  have hlt := hy.2.trans_le h3
  exact hlt.not_ge (hc.2 (show y ∈ T from
    ⟨⟨(h1.trans hy.1).le,hlt.le.trans hcb⟩,(min_le_left r (densityE b)).trans h⟩))

theorem field_zero (ha : a ∈ Icc (0:ℝ) (1/2)) (hz : densityE a = 0) : field a = 0 := by
  have u := bound ha
  rw [hz,mul_zero] at u
  exact sq_eq_zero_iff.mp (le_antisymm u (sq_nonneg _))

theorem criterion (ha : 0 < a) (hz : densityE a = 0) (hK : 0 ≤ K) (hr : 0 < r) :
    (∀ x ∈ Icc a (1/2:ℝ), densityE x = 0) ↔
      ∀ q : ℚ, (q:ℝ) ∈ Ioo a (1/2:ℝ) → 0 < densityE q → densityE q < r →
        -(K * weight q) ≤ field q := by
  constructor
  · intro h q hq e
    exact absurd (h q (Ioo_subset_Icc_self hq)) e.ne'
  intro h x hx
  apply le_antisymm _ (density_nonneg ⟨ha.le.trans hx.1,hx.2⟩)
  by_contra! he
  have hl := hx.1.lt_of_ne fun t => he.ne' (t ▸ hz)
  obtain ⟨u,v,h1,h2,h3,h4⟩ := small_return ha hl hx.2 hz he hK hr
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h2
  obtain ⟨e,e',k⟩ := h4 q ⟨hq,hq'⟩
  exact k.not_ge (h q ⟨h1.trans hq,hq'.trans_le (h3.trans hx.2)⟩ e e')

theorem single {p : ℝ}
    (hp : IsLeast {x : ℝ | x ∈ Icc 0 (1/2:ℝ) ∧ densityE x = 0} p)
    (hK : 0 ≤ K) (hr : 0 < r)
    (test : ∀ q : ℚ, (q:ℝ) ∈ Ioo p (1/2:ℝ) → 0 < densityE q → densityE q < r →
      -(K * weight q) ≤ field q) :
    ∀ x ∈ Icc p (1/2:ℝ), densityE x = 0 := by
  have h : 0 < p := hp.1.1.1.lt_of_ne fun e => by
    have hh := field_zero hp.1.1 hp.1.2
    rw [← e,field] at hh
    norm_num at hh
  exact (criterion h hp.1.2 hK hr).mpr test

end
end Theory.KitaevBlock.Bulk
