import ProbeCells

/-!
# The passing cells converge pointwise to the zero set
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

def zeroWindow : Set ℝ := {α | α ∈ Icc (11/24:ℝ) (1/2) ∧ densityE α = 0}

theorem bins_at_closest (ha : α ≤ 1/2) (hm : 0 < m) : α ∈ bin m (closest m α) := by
  have h0 : 0 ≤ 24*(m:ℝ)*(1/2-α)+1/2 :=
    add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ha)) (by norm_num)
  have h1 : (closest m α:ℝ) ≤ 24*(m:ℝ)*(1/2-α)+1/2 := Nat.floor_le h0
  have h2 : 24*(m:ℝ)*(1/2-α)+1/2 < (closest m α:ℝ)+1 := Nat.lt_floor_add_one _
  rw [bin,mem_Ioc,sample,widthHalf]
  constructor <;> field_simp <;> linarith only [h1,h2]

theorem union_window (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hm : 0 < m) :
    α ∈ unionCells m ↔ PassNear m α := by
  rw [union_iff]
  constructor
  · rintro ⟨j,hj,hb⟩
    have hc := bins_at_closest ha.2 hm
    have he : j = closest m α := by
      rcases lt_trichotomy j (closest m α) with hl|he|hr
      · exact (Set.disjoint_left.mp (ordered_bins hm hl) hc hb).elim
      · exact he
      · exact (Set.disjoint_left.mp (ordered_bins hm hr) hb hc).elim
    subst j
    exact (in_good.mp hj).2
  · exact fun h => ⟨_,in_good.mpr ⟨closest_le ha.1 m,h⟩,bins_at_closest ha.2 hm⟩

theorem spread (hm : 0 < m) (h : α ∈ unionCells m) :
    α ∈ Ioc (11/24-widthHalf m) (1/2+widthHalf m) := by
  obtain ⟨j,hj,hb⟩ := union_iff.mp h
  have ht := sample_mem hm (in_good.mp hj).1
  rw [bin,mem_Ioc] at hb
  constructor <;> linarith only [hb.1,hb.2,ht.1,ht.2]

theorem union_subset (hm : 0 < m) : unionCells m ⊆ Icc (0:ℝ) 1 := by
  intro α h
  have h1 := spread hm h
  have h2 : widthHalf m ≤ 1/48 := by
    have h3 : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  constructor <;> linarith only [h1.1,h1.2,h2]

theorem tiny (he : 0 < ε) : ∀ᶠ m in atTop, widthHalf m < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop (0:ℕ)] with m hm hm0
  have hk' : (k:ℝ) ≤ m := by exact_mod_cast hm
  have hh := (div_lt_iff₀ he).mp (hk.trans_le hk')
  rw [widthHalf,div_lt_iff₀ (by positivity : (0:ℝ)<48*m)]
  linarith only [hh]

theorem in_limit (α : ℝ) : ∀ᶠ m in atTop, α ∈ unionCells m ↔ α ∈ zeroWindow := by
  by_cases ha : α ∈ Icc (11/24:ℝ) (1/2)
  · rcases (density_nonneg (window_mem ha)).eq_or_lt with hz|hp
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
      exact iff_of_true ((union_window ha hm).mpr (all_rows ha hz.symm hm)) ⟨ha,hz.symm⟩
    · obtain ⟨k,hk,hh⟩ := fail_large ha hp
      filter_upwards [eventually_ge_atTop k] with m hm
      exact iff_of_false (mt (union_window ha (hk.trans_le hm)).mp (hh _ hm)) (fun h => hp.ne' h.2)
  have hn : α ∉ zeroWindow := fun h => ha h.1
  rw [mem_Icc,not_and_or,not_le,not_le] at ha
  rcases ha with hl|hr
  · filter_upwards [eventually_gt_atTop (0:ℕ),tiny (sub_pos.mpr hl)] with m hm h
    exact iff_of_false (fun hu => by linarith only [(spread hm hu).1,h]) hn
  · filter_upwards [eventually_gt_atTop (0:ℕ),tiny (sub_pos.mpr hr)] with m hm h
    exact iff_of_false (fun hu => by linarith only [(spread hm hu).2,h]) hn

end
end Theory.KitaevPauli.Ring.Probe
