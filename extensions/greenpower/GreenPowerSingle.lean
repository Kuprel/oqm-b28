import GreenPowerChange

/-!
# A scalar transfer criterion and a certificate for a single transition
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

def Valid (n k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (label : Survival.Config n → ι) (Z V : Matrix ι ι ℝ)
    (p : ℝ → ℝ) (v : ℝ → ℕ → ι → ℝ),
    Inputs label Z V k p v ∧ Change (test label k p v)

theorem Valid.transfer (h : Valid n k) (ha : a ∈ Ioo (0:ℝ) (1/2))
    (hb : b ∈ Ioo (0:ℝ) (1/2)) (hab : a < b)
    (hs : 1 ≤ score n k a) : 1 ≤ score n k b := by
  obtain ⟨ι,fi,de,label,Z,V,p,v,hi,hc⟩ := h
  rw [← test_iff hi ha] at hs
  rw [← test_iff hi hb]
  exact hc.transfer (mul_pos (count_pos n) (Survival.parameter_pos hb))
    (mul_le_mul_of_nonneg_left (Survival.parameter_order ha hab) (count_pos n).le) hs

def Crossing (a b : ℝ) : Prop := ∀ m : ℕ, ∃ n ≥ m, Pass n a → Pass n b

theorem crossing_iff (ha : a ∈ Ioo (0:ℝ) (1/2)) (hb : b ∈ Ioo (0:ℝ) (1/2)) :
    Crossing a b ↔ (densityE a = 0 → densityE b = 0) := by
  constructor
  · intro h hz
    apply zero_of_often hb
    intro m
    obtain ⟨n,hn,hs⟩ := h m
    exact ⟨n,hn,hs (pass_of_zero ha hz n)⟩
  intro h m
  by_contra! he
  have hz : densityE a = 0 := by
    apply zero_of_often ha
    intro r
    exact ⟨max r m,le_max_left _ _,(he _ (le_max_right _ _)).1⟩
  exact (he m le_rfl).2 (pass_of_zero hb (h hz) m)

theorem criterion {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    (∀ a ∈ Icc p (1/2:ℝ), densityE a = 0) ↔
      ∀ a b : ℝ, 0 < a → a < b → b < 1/2 → Crossing a b := by
  constructor
  · intro h a b ha hab hb
    rw [crossing_iff ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩]
    intro hz
    exact h b ⟨(hp.2 ⟨⟨ha.le,(hab.trans hb).le⟩,hz⟩).trans hab.le,hb.le⟩
  intro h b hb
  rcases hb.1.eq_or_lt with he|hlt
  · exact he ▸ hp.1.2
  rcases hb.2.eq_or_lt with he|hr
  · rw [he]
    exact density_half
  exact (crossing_iff ⟨hpos,hlt.trans hr⟩ ⟨hpos.trans hlt,hr⟩).mp
    (h p b hpos hlt hr) hp.1.2

theorem single_of_changes {p : ℝ}
    (h : ∀ m : ℕ, ∃ n ≥ m, Valid n (n+3))
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2:ℝ), densityE a = 0 := by
  rw [criterion hp hpos]
  intro a b ha hab hb m
  obtain ⟨n,hn,hv⟩ := h m
  exact ⟨n,hn,hv.transfer ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩ hab⟩

theorem single_of_short {p : ℝ}
    (h : ∀ m : ℕ, ∃ d ≥ m, ∃ n k, Short n k d ∧ Valid n k)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2:ℝ), densityE a = 0 := by
  intro a ha
  rcases ha.1.eq_or_lt with he|hlt
  · exact he ▸ hp.1.2
  rcases ha.2.eq_or_lt with he|hr
  · rw [he]
    exact density_half
  have hp' : p ∈ Ioo (0:ℝ) (1/2) := ⟨hpos,hlt.trans hr⟩
  have ha' : a ∈ Ioo (0:ℝ) (1/2) := ⟨hpos.trans hlt,hr⟩
  apply zero_of_short ha'
  intro m
  obtain ⟨d,hd,n,k,hs,hv⟩ := h m
  refine ⟨d,hd,n,k,hs,hv.transfer hp' ha' hlt ?_⟩
  exact (one_le_pow₀ (show (1:ℝ) ≤ 4/3 by norm_num)).trans (large_score hp' hp.1.2 _ _)

end
end Theory.KitaevPauli.Ring.GreenPower
