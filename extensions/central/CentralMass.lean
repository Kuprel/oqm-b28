import CentralExtra

/-!
# The extra-move weights sum to the normalized path count
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Polynomial

def piece (n i : ℕ) (x : ℝ) : ℝ :=
  ((extra n (steps n) i : ℝ) / ((n+3:ℕ):ℝ)^(steps n)) * profile i (steps n) x

theorem piece_nonneg (hx : x ∈ Icc (0:ℝ) 1) (n i : ℕ) : 0 ≤ piece n i x :=
  mul_nonneg (by positivity) (profile_nonneg _ _ hx)

theorem piece_sum (hx : x ∈ Ico (0:ℝ) 1) (n : ℕ) :
    mass ((1-x)/2) n (steps n) = ∑ i ∈ Finset.range (steps n+1), piece n i x := by
  have xp := sub_pos.mpr hx.2
  have hs : parameter ((1-x)/2) = x/(1-x) := by
    unfold parameter
    field_simp
    ring
  have ht : 1+x/(1-x) = 1/(1-x) := by field_simp; ring
  rw [normalized,hs]
  change value (x/(1-x)) (polynomial n (steps n)) / _ / _ = _
  have hy : x/(1-x)/(1/(1-x)) = x := by field_simp
  rw [expand_value (div_nonneg hx.1 xp.le),ht,hy,extra_value,Finset.mul_sum,Finset.sum_div,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [piece,profile,two_mul,pow_add,div_pow,one_pow]
  field_simp

theorem piece_le (hx : x ∈ Ico (0:ℝ) 1) (hi : i ≤ steps n) :
    piece n i x ≤ mass ((1-x)/2) n (steps n) := by
  rw [piece_sum hx]
  exact Finset.single_le_sum (fun l _ => piece_nonneg (Ico_subset_Icc_self hx) n l)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem piece_upper (hx : x ∈ Ico (0:ℝ) 1) (hi : i ≤ steps n) :
    piece n i x ≤ 2^(n+3) := by
  apply (piece_le hx hi).trans
  rcases hx.1.eq_or_lt with rfl|ht
  · rw [sub_zero]
    exact (end_bounds n _).2
  have ha : (1-x)/2 ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith [hx.2],by linarith⟩
  exact (mass_bounds ha n _).2.trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (root_nonneg ha n) (root_le_one ha n)))

theorem big_piece (hx : x ∈ Ico (0:ℝ) 1) (hz : densityE ((1-x)/2) = 0) (n : ℕ) :
    ∃ i ≤ steps n, (1/8:ℝ)^(n+3) ≤ piece n i x := by
  have ha : (1-x)/2 ∈ Ioc (0:ℝ) (1/2) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  by_contra! h
  have hsum : mass ((1-x)/2) n (steps n) <
      ∑ _ ∈ Finset.range (steps n+1), (1/8:ℝ)^(n+3) := by
    rw [piece_sum hx]
    exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      fun i hi => h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  exact hsum.not_ge ((many_terms n).trans (mass_floor ha hz n))

end
end Theory.KitaevPauli.Ring.Central
