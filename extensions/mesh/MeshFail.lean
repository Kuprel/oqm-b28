import MeshBudget

/-!
# Quantitative information from a single failed comparison
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe.Mesh
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter KitaevBlock.Tilt
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

theorem budget_piece (hx : x ∈ Ico (0:ℝ) 1) (hN : 162 ≤ n+3)
    (he : ringE ((1-x)/2) n ≤ 99/100) :
    ∃ i ≤ steps n, (1/8:ℝ)^(n+3) ≤ piece n i x := by
  have ha : (1-x)/2 ∈ Ioc (0:ℝ) (1/2) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  by_contra! h
  have hsum : mass ((1-x)/2) n (steps n) <
      ∑ _ ∈ Finset.range (steps n+1), (1/8:ℝ)^(n+3) := by
    rw [piece_sum hx]
    exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      fun i hi => h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  exact hsum.not_ge ((piece_budget hN).trans (budget_mass hN ha he))

theorem budget_large (hx : x ∈ Ioc (0:ℝ) (1/12)) (hN : 162 ≤ n+3)
    (heR : ringE ((1-x)/2) n ≤ 99/100)
    (hl : 27*(n+3) < focus n x) :
    1 ≤ (2:ℝ)^(32*(n+3)) * scaled n (focus n x) x := by
  have ha := Ioc_subset_Icc_self hx
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  obtain ⟨i,hi,h⟩ := budget_piece (Ioo_subset_Ico_self hx') hN heR
  have hj := index_lt n ha
  have h1 := index_left n hx.1.le
  have h2 := (index_right n x).le
  have he := piece_before ha hi h hl h2
  have hi' : 5*i ≤ steps n := (Nat.mul_le_mul_left 5 he).trans (index_short n ha)
  have hu := cheap_fill hx' hx.2 hl hj h1 h2 he hi' h
  have hp : 1 ≤ (2:ℝ)^(3*(n+3)) * piece n i x := by
    rw [pow_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← mul_pow,show (2:ℝ)^3*(1/8)=1 by norm_num,one_pow]
  have hm := mul_le_mul hp hu zero_le_one (zero_le_one.trans hp)
  rw [one_mul,mul_mul_mul_comm,← pow_add,show 3*(n+3)+29*(n+3) = 32*(n+3) by omega] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left
    (fill (Ioo_subset_Icc_self hx') he hj.le) (by positivity))

theorem budget_high (hx : x ∈ Icc (0:ℝ) (1/12)) (hN : 162 ≤ n+3)
    (heR : ringE ((1-x)/2) n ≤ 99/100) : High n (focus n x) := by
  rcases le_or_gt (focus n x) (27*(n+3)) with h|h
  · exact high_short (index_short n hx) h
  have hx0 : 0 < x := by
    by_contra! hx'
    have he : x = 0 := le_antisymm hx' hx.1
    simp [he,focus] at h
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨hx0,by linarith [hx.2]⟩
  exact (high_iff hi _ _).mpr ((prob_le (Ioo_subset_Icc_self hi) (index_mode n hx).1).trans
    (budget_large ⟨hx0,hx.2⟩ hN heR h))


theorem fail_energy (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hf : ¬ Test n α) :
    99/100 < ringE α n := by
  by_contra! he
  exact hf (budget_high (transform_mem ha) (failure_size ha hf)
    (by rwa [show (1-(1-2*α))/2 = α by ring]))

theorem fail_density (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hf : ¬ Test n α) :
    37/50 < ((n+3:ℕ):ℝ)*densityE α := by
  linarith only [fail_energy ha hf,ring_top_quarter n (window_mem ha)]

theorem pass_density (ha : α ∈ Icc (11/24:ℝ) (1/2)) (ht : Test n α) :
    ((n+3:ℕ):ℝ)*densityE α < 25/2 := by
  rcases ha.2.eq_or_lt with h|h
  · rw [h,density_half]; norm_num
  have hx : 1-2*α ∈ Ioc (0:ℝ) (1/12) := ⟨by linarith,by linarith [ha.1]⟩
  have he := high_mass hx ht
  rw [show (1-(1-2*α))/2 = α by ring] at he
  have hu := mass_energy (show α ∈ Ioo (0:ℝ) (1/2) from ⟨by linarith [ha.1],h⟩) he
  linarith only [hu,(abs_le.mp (quarter n (window_mem ha))).1]

end
end Theory.KitaevPauli.Ring.Probe.Mesh
