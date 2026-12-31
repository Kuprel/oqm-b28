import HitLimit

/-!
# An exponential separation at equal excursion lengths
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

theorem short_all (ha : α ∈ Ioo (0:ℝ) (1/2)) (h : 0 < densityE α) :
    ∃ y ∈ Ioo (0:ℝ) 1, ∀ n j, law α n j ≤ y^j := by
  obtain ⟨y,hy,hn⟩ := short_returns ha h
  obtain ⟨m,hm⟩ := eventually_atTop.mp hn
  have hr (l : ℕ) : ∃ z ∈ Ioo y 1, ∀ n < l, rate α n < z := by
    induction l with
    | zero =>
      obtain ⟨z,hz⟩ := exists_between hy.2
      exact ⟨z,hz,fun n hn => by omega⟩
    | succ l ih =>
      obtain ⟨z,hz,hh⟩ := ih
      obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hz.2 ((rate_order ha l).2.1.trans_lt (root_strict ha l)))
      obtain ⟨h1,h2⟩ := max_lt_iff.mp hb
      refine ⟨b,⟨hz.1.trans h1,hb'⟩,fun n hn => ?_⟩
      rcases (Nat.le_of_lt_succ hn).eq_or_lt with e|e
      · exact e.symm ▸ h2
      exact (hh n e).trans h1
  obtain ⟨z,hz,ht⟩ := hr m
  refine ⟨z,⟨hy.1.trans hz.1,hz.2⟩,fun n j => ?_⟩
  rcases lt_or_ge n m with he|he
  · exact ((rate_mem ha n).2 j).trans (pow_le_pow_left₀ (rate_mem ha n).1 (ht n he).le j)
  exact (hm n he j).trans (pow_le_pow_left₀ hy.1.le hz.1.le j)

def Separation (α β : ℝ) : Prop :=
  ∃ b : ℝ, 1 < b ∧ ∀ᶠ n in atTop, ∀ᶠ k in atTop,
    b^(2*k) * law β n (2*k) < law α n (2*k)

theorem separated (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (he : densityE α = 0) (hp : 0 < densityE β) : Separation α β := by
  obtain ⟨y,hy,hh⟩ := short_all hb hp
  obtain ⟨z,hz,hz'⟩ := exists_between hy.2
  have hl := hy.1.trans hz
  have hv := hy.1
  refine ⟨z/y,(one_lt_div hv).mpr hz,?_⟩
  filter_upwards [long_returns ha he ⟨hl.le,hz'⟩] with n hn
  filter_upwards [hn] with k hk
  apply lt_of_le_of_lt _ hk
  simpa only [← mul_pow,div_mul_cancel₀ _ hv.ne'] using
    (mul_le_mul_of_nonneg_left (hh n (2*k)) (show 0 ≤ (z/y)^(2*k) by positivity))

theorem separated_iff (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (he : densityE α = 0) : Separation α β ↔ 0 < densityE β := by
  refine ⟨fun h => ?_,separated ha hb he⟩
  obtain ⟨b,hb',h⟩ := h
  rcases (density_nonneg (Ioo_subset_Icc_self hb)).eq_or_lt with hz|hz
  · have hp : 0 < b := zero_lt_one.trans hb'
    obtain ⟨n,h1,h2⟩ := (h.and (long_returns hb hz.symm
      ⟨(inv_nonneg.mpr hp.le),inv_lt_one_of_one_lt₀ hb'⟩)).exists
    obtain ⟨k,hk,hk'⟩ := (h1.and h2).exists
    have hlt := (lt_trans (mul_lt_mul_of_pos_left hk' (pow_pos hp (2*k))) hk)
    rw [← mul_pow,mul_inv_cancel₀ hp.ne',one_pow] at hlt
    exact False.elim (hlt.not_ge ((law_decay ha n _).trans
      (pow_le_one₀ (root_nonneg ha n) (root_le_one ha n))))
  exact hz

theorem single_iff (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hl : 0 < p) :
    (∀ a ∈ Icc p (1/2:ℝ), densityE a = 0) ↔ ∀ a ∈ Ioo p (1/2:ℝ), ¬ Separation p a := by
  have ht (a : ℝ) (ha : a ∈ Ioo p (1/2:ℝ)) : Separation p a ↔ 0 < densityE a :=
    separated_iff ⟨hl,ha.1.trans ha.2⟩ ⟨hl.trans ha.1,ha.2⟩ hp.1.2
  constructor
  · exact fun h a ha hs => ((ht a ha).mp hs).ne' (h _ (Ioo_subset_Icc_self ha))
  intro h a ha
  rcases ha.1.eq_or_lt with rfl|h1
  · exact hp.1.2
  rcases ha.2.eq_or_lt with rfl|h2
  · exact density_half
  exact le_antisymm (not_lt.mp (mt (ht a ⟨h1,h2⟩).mpr (h a ⟨h1,h2⟩)))
    (density_nonneg ⟨(hl.trans h1).le,h2.le⟩)

end
end Theory.KitaevPauli.Ring.Hit
