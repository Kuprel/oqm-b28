import LocusMark

/-!
# Every bulk zero is near a negative coefficient at every positive length
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Locus
open Return Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k i j L : ℕ} {x y u v e s t r a b p : ℝ}


theorem little_tail (n : ℕ) :
    ((size n:ℝ)+1)*(1/(30:ℝ)^n) ≤ 1/(6:ℝ)^n := by
  apply le_trans (mul_le_mul_of_nonneg_right (range_card n) (by positivity : (0:ℝ) ≤ 1/30^n))
  rw [show (30:ℝ) = 5*6 by norm_num,mul_pow]
  field_simp
  exact le_rfl

theorem nowhere (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1)
    (h : ∀ y ∈ row n, 1 ≤ (n:ℝ)*(x-y)^2) :
    average n x ≤ (5/12:ℝ)^n := by
  have he : ∀ i ∈ Finset.range (size n+1),
      profile n (n*n) i * weight (size n) i x ≤
        1/(4:ℝ)^n * weight (size n) i x + 1/(30:ℝ)^n := by
    intro i hi
    have hk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp := weight_nonneg (Ioo_subset_Icc_self hx) (size n) i
    by_cases hy : Marked n i
    · have hz := far_weight hn hk hx (h _ ⟨i,hy,rfl⟩)
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (by positivity) hp))
      exact (mul_le_of_le_one_left hp (profile_bounds _ _ _).2).trans hz
    · apply le_trans _ (le_add_of_nonneg_right (by positivity))
      exact mul_le_mul_of_nonneg_right (not_lt.mp (mt (mark_iff hk).mpr hy)) hp
  apply le_trans (Finset.sum_le_sum he)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,total,mul_one,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact (add_le_add_right (little_tail n) _).trans (margin_sum hn)

theorem nearby (hn : 0 < n) (hx : x ∈ zeroSet) :
    ∃ y ∈ row n, (n:ℝ)*(x-y)^2 < 1 := by
  rcases hx.1.1.eq_or_lt with h|h
  · exact ⟨0,zero_row hn,by rw [← h]; norm_num⟩
  have h₁ : x < 1 := by
    apply lt_of_le_of_ne hx.1.2
    intro he
    have hu := hx.2
    rw [he,physical,sub_self,zero_div,density_origin] at hu
    norm_num at hu
  obtain ⟨t,ht,hx'⟩ := find_parameter (show x ∈ Ioo (0:ℝ) 1 from ⟨h,h₁⟩)
  by_contra! hno
  have hz := hx.2
  rw [← hx',of_parameter ht] at hz
  have he := margin ht hz hn
  rw [hx'] at he
  exact he.not_ge (nowhere hn ⟨h,h₁⟩ hno)

end
end Theory.KitaevCut.Locus
