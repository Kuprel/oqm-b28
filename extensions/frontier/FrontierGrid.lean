import CentralTest
import PathGapLimit

/-!
# The cells of the one-coefficient test
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Frontier
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

/-- Denominator of the grid spacing. -/
def spanN (n : ℕ) := 2 * (trials n + 1)

def ceilingIndex (n : ℕ) := (trials n + 1) / 12

def point (n j : ℕ) : ℝ := 1/2 - (j:ℝ) / spanN n

theorem span_pos (n : ℕ) : (0:ℝ) < spanN n := by
  unfold spanN
  positivity

theorem point_zero (n : ℕ) : point n 0 = 1/2 := by simp [point]

theorem point_step (n j : ℕ) :
    point n (j+1) = point n j - 1 / spanN n := by
  rw [point,point,Nat.cast_add,Nat.cast_one,add_div,sub_add_eq_sub_sub]

theorem point_anti (n : ℕ) : StrictAnti (point n) := by
  intro i j hij
  have hh : (i:ℝ) < j := by exact_mod_cast hij
  exact sub_lt_sub_left (div_lt_div_of_pos_right hh (span_pos n)) _

theorem point_le_half (n j : ℕ) : point n j ≤ 1/2 :=
  (point_anti n).antitone (Nat.zero_le j) |>.trans_eq (point_zero n)

theorem point_iff (ha : α ≤ 1/2) (n j : ℕ) :
    α ≤ point n j ↔ j ≤ Central.index n α := by
  have hx : 0 ≤ ((trials n:ℝ)+1)*(1-2*α) := mul_nonneg (by positivity) (by linarith)
  rw [point,Central.index,focus,Nat.le_floor_iff hx,le_sub_comm,div_le_iff₀ (span_pos n)]
  rw [spanN,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  have ht : (1/2-α)*(2*((trials n:ℝ)+1)) = ((trials n:ℝ)+1)*(1-2*α) := by ring
  rw [ht]

theorem at_point (n j : ℕ) : Central.index n (point n j) = j := by
  apply le_antisymm _ ((point_iff (point_le_half n j) n j).mp le_rfl)
  apply Nat.le_of_lt_succ
  exact lt_of_not_ge (fun h => ((point_anti n) (Nat.lt_succ_self j)).not_ge
    ((point_iff (point_le_half n j) n _).mpr h))

theorem ceilingIndex_eq (n : ℕ) : ceilingIndex n = Central.index n (11/24) := by
  suffices H : ∀ j, j ≤ ceilingIndex n ↔ j ≤ Central.index n (11/24) from
    le_antisymm ((H _).mp le_rfl) ((H _).mpr le_rfl)
  intro j
  rw [ceilingIndex,Nat.le_div_iff_mul_le (by decide : 0 < 12),
    ← point_iff (by norm_num : (11/24:ℝ) ≤ 1/2),point,le_sub_comm,div_le_iff₀ (span_pos n)]
  rw [spanN,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  have h : j * 12 ≤ trials n + 1 ↔ (j:ℝ)*12 ≤ (trials n:ℝ)+1 := by norm_cast
  rw [h]
  constructor <;> intro ht <;> linarith

theorem point_mem (hj : j ≤ ceilingIndex n) : point n j ∈ Icc (11/24:ℝ) (1/2) :=
  ⟨(point_iff (by norm_num) n j).mpr (by rwa [← ceilingIndex_eq]),point_le_half n j⟩

theorem cell (ha : α ≤ 1/2) (n : ℕ) :
    α ∈ Ioc (point n (Central.index n α + 1)) (point n (Central.index n α)) :=
  ⟨lt_of_not_ge fun h => (Nat.not_succ_le_self _) ((point_iff ha n _).mp h),
    (point_iff ha n _).mpr le_rfl⟩

theorem at_ceiling (ha : (11/24:ℝ) ≤ α) (n : ℕ) : Central.index n α ≤ ceilingIndex n :=
  (index_anti n ha).trans_eq (ceilingIndex_eq n).symm

theorem grid_small (he : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m, (1:ℝ) / spanN n < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  refine ⟨m,fun n hn => ?_⟩
  have h : m ≤ spanN n := by unfold spanN trials steps; nlinarith
  have h' : (m:ℝ) ≤ spanN n := by exact_mod_cast h
  rw [div_lt_iff₀ (span_pos n),mul_comm]
  exact (div_lt_iff₀ he).mp (hm.trans_le h')

end
end Theory.KitaevPauli.Ring.Frontier
