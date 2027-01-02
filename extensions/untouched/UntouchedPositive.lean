import UntouchedCounts

/-! Nonnegative spin moments and the first correction to the multinomial count. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Untouched
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

theorem nonnegative (n k : ℕ) (s : Mask n) (hs : s.card+k < n+3)
    (a : Two) (i j : ℕ) : 0 ≤ readout s (freq n k a i j) := by
  induction k generalizing s a with
  | zero =>
    simp only [readout,freq,build,Nat.cast_one,← Finset.sum_mul]
    exact mul_nonneg (initial s (by omega)) (Nat.cast_nonneg _)
  | succ k ih =>
    rw [readout_succ]
    refine Finset.sum_nonneg fun v _ => nonneg_step _ _ _ _ _ ?_ ?_ ?_
    all_goals exact fun t ht => ih t (by omega) _

theorem total (n k : ℕ) (a : Two) (i j : ℕ) :
    readout ∅ (freq n k a i j) = tally a i j (color n k) := by
  simp only [readout,phase_empty,one_mul,color,tally_sum,freq]

def baseline (n : ℕ) : Two := ((n+3:ℕ):Two)*(1+X+C X)

theorem first_step (n k : ℕ) (a : Two) (i j : ℕ) :
    tally (a*baseline n) i j (color n k) =
      (n+3:ℕ)*(tally a i j (color n k)+tally (a*X) i j (color n k)+
        tally (a*C X) i j (color n k)) := by
  have he (p : Two) : a*baseline n*p = ((n+3:ℕ):Two)*(a*p+a*X*p+a*C X*p) := by
    unfold baseline
    ring
  simp only [tally,he,nat_cell,add_cell]
  simp only [Nat.cast_mul,Nat.cast_add]

theorem gain (n k : ℕ) (a : Two) (i j : ℕ) :
    tally a i j (color n (k+1)) = tally (a*baseline n) i j (color n k) +
      ∑ v : Site n, readout (swapBit ∅ (v+1)) (freq n k (a*X) i j) := by
  have he (v : Site n) (u : Config n) : phase ∅ (turn v u) = phase ∅ u := by
    rw [phase_empty,phase_empty]
  rw [← total,readout_succ,first_step]
  simp only [same _ _ _ _ _ (he _),total,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem above (n k : ℕ) (hk : k < n+3) (a : Two) (i j : ℕ) :
    tally (a*baseline n^k) i j (color n 0) ≤ tally a i j (color n k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',← mul_assoc,gain]
    apply (ih (by omega) _).trans
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ =>
      nonnegative n k _ (by
        have h := swap_size (∅ : Mask n) (v+1)
        simp only [Finset.card_empty] at h
        omega) _ _ _)

theorem baseline_bound (n k : ℕ) (hk : k < n+3) (i j : ℕ) :
    cell (baseline n^k * ((2^(n+2):ℕ):Two)) i j ≤ entry n k i j := by
  have h := above n k hk 1 i j
  simp only [color_zero,tally,one_mul,Nat.cast_le] at h
  exact h

end
end Theory.KitaevPauli.Ring.Untouched
