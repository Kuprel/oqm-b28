import SurvivalOrder

/-!
# Comparing path counts on unbounded ring sizes

The comparison can depend on the pair of parameters. A sufficient
integer test is independent of them and implies monotonicity of the
physical energy density itself.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevPauli.Ring.Survival
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k : ℕ} {a b r s t c d p K x y α β : ℝ}

def Along (α β : ℝ) : Prop :=
  ∀ m : ℕ, ∃ n ≥ m, mass α n ((n+3)^2) ≤ mass β n ((n+3)^2)

theorem Along.density (h : Along α β) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hb : β ∈ Ioo (0:ℝ) (1/2)) : densityE β ≤ densityE α := by
  by_contra! he
  have hd := sub_pos.mpr he
  obtain ⟨m,hm⟩ := exists_nat_gt (19/(densityE β - densityE α))
  obtain ⟨n,hn,hp⟩ := h m
  have ht : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hn.trans (by omega : n ≤ n+3)
  have hl := (div_lt_iff₀ hd).mp (hm.trans_le ht)
  have h1 := (abs_le.mp (ring_error (Ioo_subset_Icc_self ha) n)).2
  have h2 := (abs_le.mp (ring_error (Ioo_subset_Icc_self hb) n)).1
  linarith only [h1,h2,hl,finite ha hb hp]

def IntegerComparison : Prop := ∀ m : ℕ, ∃ n ≥ m, Adjacent n ((n+3)^2)

theorem IntegerComparison.density (h : IntegerComparison) :
    AntitoneOn densityE (Ioo (0:ℝ) (1/2)) := by
  intro α ha β hb hab
  rcases eq_or_lt_of_le hab with e|hlt
  · exact le_of_eq (congrArg densityE e.symm)
  apply Along.density _ ha hb
  intro m
  obtain ⟨n,hn,hp⟩ := h m
  exact ⟨n,hn,hp.compare ha hb hlt⟩

theorem interval (h : ∀ α β : ℝ, 0 < α → α < β → β < 1/2 → Along α β)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  intro a ha
  rcases ha.1.eq_or_lt with he|hlt
  · exact he ▸ hp.1.2
  rcases ha.2.eq_or_lt with he|hr
  · rw [he]
    exact density_half
  have hl := (h p a hpos hlt hr).density ⟨hpos,hlt.trans hr⟩ ⟨hpos.trans hlt,hr⟩
  rw [hp.1.2] at hl
  exact le_antisymm hl (density_nonneg ⟨(hpos.trans hlt).le,hr.le⟩)

theorem single_of_counts (h : IntegerComparison)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply interval _ hp hpos
  intro α β hα hlt hβ m
  obtain ⟨n,hn,ht⟩ := h m
  exact ⟨n,hn,ht.compare ⟨hα,hlt.trans hβ⟩ ⟨hα.trans hlt,hβ⟩ hlt⟩

end
end Theory.KitaevPauli.Ring.Survival
