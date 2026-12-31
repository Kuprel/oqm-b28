import TrailTail

/-!
# One length at each size detects a second transition
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def Separation (α β : ℝ) : Prop :=
  ∃ b : ℝ, 1 < b ∧ ∀ᶠ n in atTop, b^((n+3)^2) * sample β n < sample α n

theorem separated_iff (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (he : densityE α = 0) : Separation α β ↔ 0 < densityE β := by
  constructor
  · rintro ⟨b,hb',hh⟩
    rcases (density_nonneg (Ioo_subset_Icc_self hb)).eq_or_lt with hz|hz
    · obtain ⟨n,h1,h2⟩ := (hh.and (prefer hb hz.symm hb')).exists
      exact False.elim (h1.not_ge ((unit_cap ha n).trans h2))
    exact hz
  intro hp
  obtain ⟨b,hb',hh⟩ := tiny hb hp (div_pos (cost_mem ha).1 (by norm_num : (0:ℝ)<30))
  refine ⟨b,hb',?_⟩
  filter_upwards [hh,medium ha he] with n h1 h2
  exact h1.trans_le h2

theorem single_iff (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hl : 0 < p) :
    (∀ a ∈ Icc p (1/2:ℝ), densityE a = 0) ↔ ∀ a ∈ Ioo p (1/2:ℝ), ¬ Separation p a := by
  rw [Hit.single_iff hp hl]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  have h1 : p ∈ Ioo (0:ℝ) (1/2) := ⟨hl,ha.1.trans ha.2⟩
  have h2 : a ∈ Ioo (0:ℝ) (1/2) := ⟨hl.trans ha.1,ha.2⟩
  rw [separated_iff h1 h2 hp.1.2,Hit.separated_iff h1 h2 hp.1.2]

def Compare (α β : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ n ≥ m, c^(n+3) * sample α n ≤ sample β n

theorem compare_of_zero (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (he : densityE β = 0) : Compare α β := by
  refine ⟨cost β/30,div_pos (cost_mem hb).1 (by norm_num),fun m => ?_⟩
  obtain ⟨n,hn,hh⟩ := ((eventually_ge_atTop m).and (medium hb he)).exists
  exact ⟨n,hn,(mul_le_of_le_one_right
    (pow_nonneg (div_nonneg (cost_mem hb).1.le (by norm_num)) _) (unit_cap ha n)).trans hh⟩

theorem no_separation (ha : α ∈ Ioo (0:ℝ) (1/2)) (h : Compare α β) :
    ¬ Separation α β := by
  obtain ⟨c,hc,h⟩ := h
  rintro ⟨b,hb,hs⟩
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat 3)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hs.and (ht.eventually (eventually_ge_atTop (1/c))))
  obtain ⟨n,hn,hh⟩ := h m
  obtain ⟨h1,h2⟩ := hm n hn
  have h0 := (div_le_iff₀ hc).mp (show 1/c ≤ b^(n+3) from h2)
  have hl := pow_le_pow_left₀ zero_le_one h0 (n+3)
  rw [one_pow,mul_pow,← pow_mul,← sq] at hl
  have hu := mul_le_mul_of_nonneg_left hh (pow_nonneg (zero_le_one.trans hb.le) ((n+3)^2))
  rw [← mul_assoc] at hu
  exact h1.not_ge ((le_mul_of_one_le_left (law_nn ha _ _) hl).trans hu)

theorem single_iff_compare (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hl : 0 < p) :
    (∀ a ∈ Icc p (1/2:ℝ), densityE a = 0) ↔ ∀ a ∈ Ioo p (1/2:ℝ), Compare p a := by
  constructor
  · intro h a ha
    exact compare_of_zero ⟨hl,ha.1.trans ha.2⟩ ⟨hl.trans ha.1,ha.2⟩ (h _ (Ioo_subset_Icc_self ha))
  intro h
  exact (single_iff hp hl).mpr fun a ha => no_separation ⟨hl,ha.1.trans ha.2⟩ (h a ha)

end
end Theory.KitaevPauli.Ring.Trail
