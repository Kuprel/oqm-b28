import InitialRangePascal

/-!
# Binomial propagation of the neighboring-count differences
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InitialRange
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward WalkGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def source (n l : ℕ) : ℕ → ℝ
  | 0 => 2 * D n l 0
  | j+1 => ((j:ℝ)+3)*D n l (j+1) - (2*(l:ℝ)-j)*D n l j

def age (k l : ℕ) := 2*(k-(l+1))

def history (n k j : ℕ) :=
  ∑ l ∈ Finset.range k, spread (source n l) (age k l) j

theorem advance_sum (n k j : ℕ) :
    history n (k+1) j =
      (∑ l ∈ Finset.range k, spread (source n l) (age k l + 2) j) + source n k j := by
  rw [history,Finset.sum_range_succ,show age (k+1) k = 0 by unfold age; omega,spread_start]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have := Finset.mem_range.mp hl
  rw [show age (k+1) l = age k l + 2 by unfold age; omega]

theorem history_zero (n k : ℕ) :
    history n (k+1) 0 = history n k 0 + 2*D n k 0 := by
  rw [advance_sum]
  simp only [history,spread_zero,source]

theorem history_one (n k : ℕ) :
    history n (k+1) 1 = history n k 1 + 2 * history n k 0 +
      3 * D n k 1 - 2 * (k:ℝ) * D n k 0 := by
  rw [advance_sum]
  simp only [history,spread_one,Finset.sum_add_distrib,← Finset.mul_sum,
    source,Nat.cast_zero,zero_add,sub_zero]
  ring

theorem history_two (n k j : ℕ) :
    history n (k+1) (j+2) = history n k (j+2) + 2 * history n k (j+1) +
    history n k j + ((j:ℝ)+1+3)*D n k (j+2) - (2*(k:ℝ)-((j:ℝ)+1))*D n k (j+1) := by
  rw [advance_sum]
  simp only [history,spread_two,Finset.sum_add_distrib,← Finset.mul_sum,source,Nat.cast_succ]
  ring

theorem as_history (n k j : ℕ) : R n k (j+1) = history n k j := by
  induction k generalizing j with
  | zero =>
    rw [R_empty n _ (by omega)]
    simp [history]
  | succ k ih =>
    match j with
    | 0 => rw [R_one,ih 0,history_zero]
    | 1 =>
      have hz : R n k 0 = 0 := by rw [R,excess_zero,zero_div]
      rw [R_step n k 0,ih 1,ih 0,hz,history_one]
      norm_num
    | j+2 =>
      rw [R_step n k (j+1),ih (j+2),ih (j+1),ih j,history_two,Nat.cast_succ]

end
end Theory.KitaevPauli.Ring.InitialRange
