import InitialRangeGain

/-!
# Strict comparisons through an unbounded number of marks
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InitialRange
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward WalkGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem small_column (h : 1000 * (n+3) * j ≤ k) :
    (j:ℝ) ≤ (1998 * sites n)⁻¹ * (((2*k:ℕ):ℝ)-j) := by
  have hp := sites_pos n
  have hl : 1000 * sites n * (j:ℝ) ≤ k := by unfold sites; exact_mod_cast h
  have ht := mul_le_mul_of_nonneg_right (sites_lb n) (Nat.cast_nonneg (α := ℝ) j)
  rw [le_inv_mul_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hl,ht,Nat.cast_nonneg (α := ℝ) j]

theorem margin (hn : 512 < n+3) (hmin : n+3 ≤ k)
    (hmax : k ≤ 100*(n+3)^2) (h : 1000*(n+3)*j ≤ k) :
    coeff (2*k) j * sites n / 333 ≤ R n k (j+1) := by
  have hp := sites_pos n
  have hj : j ≤ 2*k := by nlinarith
  refine net hn (by positivity) hj (small_column h) ?_ hmin hmax
  apply le_of_eq
  field_simp

theorem strict (hn : 512 < n+3) (hmax : k ≤ 100*(n+3)^2)
    (h : 1000*(n+3)*j ≤ k) (hj : j+1 ≤ k) :
    (j+1+1)*count n k (j+1+1) < (2*k-(j+1))*count n k (j+1) := by
  by_cases hz : j = 0
  · exact (first_six n k).2 _ (by omega) (by omega) hj
  have hmin : n+3 ≤ k := by
    have := Nat.mul_le_mul_left (1000*(n+3)) (show 1 ≤ j by omega)
    omega
  have hc := coeff_pos (show j ≤ 2*k by omega)
  have hp := sites_pos n
  have ht := lt_of_lt_of_le (by positivity) (margin hn hmin hmax h)
  rw [R,lt_div_iff₀ (base_pos ..),zero_mul,excess,sub_pos] at ht
  have he : (2*(k:ℝ)-((j+1:ℕ):ℝ)) = ((2*k-(j+1):ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  rw [he] at ht
  unfold allC at ht
  exact_mod_cast ht

theorem square (n j : ℕ) (h : 1000*j ≤ n+3) :
    (j+1+1)*count n ((n+3)^2) (j+1+1) <
      (2*(n+3)^2-(j+1))*count n ((n+3)^2) (j+1) := by
  have hj : j+1 ≤ (n+3)^2 := by nlinarith
  by_cases hn : 512 < n+3
  · refine strict hn (by omega) ?_ hj
    nlinarith only [Nat.mul_le_mul_right (n+3) h]
  exact (first_six n _).2 _ (by omega) (by omega) hj

end
end Theory.KitaevPauli.Ring.InitialRange
