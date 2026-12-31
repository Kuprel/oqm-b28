import PascalMass

/-!
# A positive density after a zero forces exponential violations
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Pascal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

theorem shortfall (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (he : densityE α = 0) (hab : α < β) (hz : 0 ≤ z) (h : Decay (1-2*α) z)
    (hK : 1 ≤ b) (hr : Rule n ((n+3)^2) (cutoff ((n+3)^2)) (b^((n+3)^2)))
    (hx : z ≤ x) (hy : b * root β n ≤ x) : 1/32 ≤ x^(n+3) := by
  have hh := root_compare ha hb hab hz h hK hr hx hy
  have hn := root_nonneg ha n
  have hx' := hz.trans hx
  rw [sq (n+3),pow_mul,pow_mul,← mul_pow] at hh
  have h₁ := (pow_le_pow_iff_left₀ (pow_nonneg hn (n+3)) (by positivity)
    (by omega : n+3 ≠ 0)).mp hh
  linarith only [h₁,root_window ha he n]

theorem beta_bound (hb : β ∈ Ioo (0:ℝ) (1/2)) (he : 0 < densityE β) :
    ∃ m : ℕ, ∀ n ≥ m, root β n ≤ 1-densityE β := by
  obtain ⟨m,hm⟩ := exists_nat_gt (18/densityE β)
  refine ⟨m,fun n hn => ?_⟩
  have hl : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hn.trans (by omega : n ≤ n+3)
  have hp := (div_lt_iff₀ he).mp (hm.trans_le hl)
  apply sub_le_sub_left
  rw [le_div_iff₀ (by positivity)]
  linarith only [hp,(abs_le.mp (KitaevLimit.ring_error (Ioo_subset_Icc_self hb) n)).1]

theorem small_power (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, x^(n+3) < 1/32 := by
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx.2).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32)))
  exact ⟨m,fun n hn => hm _ (by omega : m ≤ n+3)⟩

theorem increase (ha : 23/50 < α) (hab : α < β) (hb : β < 1/2)
    (he : densityE α = 0) (hf : 0 < densityE β)
    (h₁ : 1 ≤ b) (h₂ : b*(1-densityE β) < 1) :
    ∃ m : ℕ, ∀ n ≥ m, ¬ Rule n ((n+3)^2) (cutoff ((n+3)^2)) (b^((n+3)^2)) := by
  have hu : α ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith,hab.trans hb⟩
  have hv : β ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith,hb⟩
  obtain ⟨z,hz,h⟩ := base_bound (r := 1-2*α) (by linarith) (by linarith)
  let x := max z (b*(1-densityE β))
  have hx : x ∈ Ioo (0:ℝ) 1 := ⟨hz.1.trans_le (le_max_left _ _),max_lt hz.2 h₂⟩
  obtain ⟨u,hu'⟩ := beta_bound hv hf
  obtain ⟨v,hv'⟩ := small_power hx
  refine ⟨max u v, fun n hn hr => (hv' n (by omega)).not_ge ?_⟩
  apply shortfall hu hv he hab hz.1.le h h₁ hr (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_left (hu' n (by omega)) (by linarith : 0 ≤ b)).trans
    (le_max_right _ _)

end
end Theory.KitaevPauli.Ring.Pascal
