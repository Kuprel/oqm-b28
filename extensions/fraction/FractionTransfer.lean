import FractionDrops

/-!
# Trading the allowed decrease for a finite energy bound
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Fraction
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Terminal
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

variable {q : ℕ}

theorem Drops.bound (h : Drops n l m q)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2)) (hab : α < β) :
    (q:ℝ)*(weight β * fraction β n l) ≤ (m:ℝ)*(weight α * fraction α n l) := by
  have hw : weight β ≤ weight α := by
    unfold weight
    exact pow_le_pow_left₀ (by linarith [hb.2]) (by linarith) _
  have hp : (q:ℝ)*fraction β n l ≤ (m:ℝ)*fraction α n l := by
    rw [fraction,fraction,mul_left_comm (q:ℝ),mul_left_comm (m:ℝ)]
    exact mul_le_mul_of_nonneg_left (h.compare (parameter_pos hb).le (parameter_order ha hab))
      (div_nonneg (by positivity) (sites_pos n).le)
  rw [mul_left_comm (q:ℝ),mul_left_comm (m:ℝ)]
  exact mul_le_mul hw hp (mul_nonneg (Nat.cast_nonneg _) (fraction_nonneg hb n l))
    (weight_pos ha).le

theorem Drops.energy (h : Drops n l m q) (hq : 0 < q)
    (hn : m ≤ n+3) (hl : (n+3)*m < l)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2)) (hab : α < β)
    (hz : densityE α = 0) : q*densityE β ≤ 9 := by
  have hu := (abs_le.mp (accuracy ha (hq.trans_le h.1) hn hl)).2
  have hv := (abs_le.mp (accuracy hb hq (h.1.trans hn)
    ((Nat.mul_le_mul_left _ h.1).trans_lt hl))).1
  rw [hz] at hu
  linarith only [hu,hv,h.bound ha hb hab]

/-- The requested precision q fixes a relative tolerance. For the length l
and the number of sites, the test can choose any common scale m as below. -/
def relaxed : Prop :=
  ∀ q : ℕ, 0 < q → ∃ n l m, m ≤ n+3 ∧ (n+3)*m < l ∧ Drops n l m q

theorem zero_transfer (h : relaxed)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2)) (hab : α < β)
    (hz : densityE α = 0) : densityE β = 0 := by
  apply le_antisymm _ (density_nonneg (Ioo_subset_Icc_self hb))
  by_contra! hp
  obtain ⟨q,hq⟩ := exists_nat_gt (9/densityE β)
  have hq' : 0 < q := by exact_mod_cast (show (0:ℝ) < q from lt_trans (by positivity) hq)
  obtain ⟨n,l,m,hn,hl,hd⟩ := h q hq'
  exact ((div_lt_iff₀ hp).mp hq).not_ge (hd.energy hq' hn hl ha hb hab hz)

theorem single_of_relaxed (h : relaxed)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  intro a ha
  rcases ha.2.eq_or_lt with rfl|hr
  · exact density_half
  rcases ha.1.eq_or_lt with rfl|hl
  · exact hp.1.2
  exact zero_transfer h ⟨hpos,hl.trans hr⟩ ⟨hpos.trans hl,hr⟩ hl hp.1.2

end
end Theory.KitaevPauli.Ring.Fraction
