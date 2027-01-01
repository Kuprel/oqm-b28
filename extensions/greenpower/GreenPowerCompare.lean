import GreenPowerThreshold

/-!
# An exponential loss between scalar moments suffices
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenPower
open UnsolvedTargets Single GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {m k : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

theorem finite_compare (ha : a ∈ Ioo (0:ℝ) (1/2)) (hb : b ∈ Ioo (0:ℝ) (1/2))
    (hc : 0 ≤ c) (h : mass n (n+3) a ≤ c^(n+3) * mass n (n+3) b) :
    a^2 * ringE b n ≤ 2*c * b^2 * ringE a n := by
  have e := (bounds ha n (n+3)).1.trans (h.trans
    (mul_le_mul_of_nonneg_left (bounds hb n (n+3)).2 (pow_nonneg hc _)))
  rw [← mul_pow,← mul_pow] at e
  have hp := level_pos n ha
  have hq := level_pos n hb
  have v : (level n a)⁻¹ ≤ c * (2 * (level n b)⁻¹) := by
    by_contra! h'
    exact (pow_lt_pow_left₀ h' (by positivity) (show n+3 ≠ 0 by omega)).not_ge e
  have w : level n b ≤ 2*c*level n a := by
    field_simp at v
    linarith only [v]
  have ca := ha.1
  have cb := hb.1
  have nc := count_pos n
  unfold level at w
  field_simp at w
  linarith only [w]

def Along (a b : ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ m : ℕ, ∃ n ≥ m,
    mass n (n+3) a ≤ c^(n+3) * mass n (n+3) b

theorem Along.zero (h : Along a b) (ha : a ∈ Ioo (0:ℝ) (1/2))
    (hb : b ∈ Ioo (0:ℝ) (1/2)) (hz : densityE a = 0) : densityE b = 0 := by
  by_contra hn
  have hd := lt_of_le_of_ne (density_nonneg (Ioo_subset_Icc_self hb)) (Ne.symm hn)
  obtain ⟨c,hc,h⟩ := h
  have ca := ha.1
  obtain ⟨m,hm⟩ := exists_nat_gt ((18*c*b^2+9*a^2)/(a^2*densityE b))
  obtain ⟨n,hmn,ht⟩ := h m
  have hle : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hmn.trans (by omega : n ≤ n+3)
  have hi := (div_lt_iff₀ (by positivity : 0 < a^2*densityE b)).mp (hm.trans_le hle)
  have eu := (abs_le.mp (KitaevLimit.ring_error (Ioo_subset_Icc_self ha) n)).2
  rw [hz,mul_zero,sub_zero] at eu
  have el := (abs_le.mp (KitaevLimit.ring_error (Ioo_subset_Icc_self hb) n)).1
  linarith only [hi,finite_compare ha hb hc ht,mul_le_mul_of_nonneg_left eu
    (by positivity : 0 ≤ 2*c*b^2),mul_le_mul_of_nonneg_left el (sq_nonneg a)]

theorem single {p : ℝ}
    (h : ∀ a b : ℝ, 0 < a → a < b → b < 1/2 → Along a b)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2:ℝ), densityE a = 0 := by
  intro a ha
  rcases ha.1.eq_or_lt with he|hlt
  · exact he ▸ hp.1.2
  rcases ha.2.eq_or_lt with he|hr
  · rw [he]
    exact density_half
  exact (h p a hpos hlt hr).zero ⟨hpos,hlt.trans hr⟩ ⟨hpos.trans hlt,hr⟩ hp.1.2

end
end Theory.KitaevPauli.Ring.GreenPower
