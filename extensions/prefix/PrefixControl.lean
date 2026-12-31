import PrefixProjection

/-!
# Size bounds for levels and lost squared norms
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Prefix
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

theorem growth_between (ht : 0 < t) (hu : Good (D t n) u 0) (h : i ≤ j) (hj : j ≤ n) :
    level t u j ≤ level t u i + (j - (i : ℝ))*t^2 := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [ih (Nat.le_of_succ_le hj),growth ht hu hj]

theorem envelope (ht : 0 < t) (hu : Good (D t n) u 0) (hi : i ≤ n) :
    level t u i ∈ Icc (1 - (n - (i : ℝ))*t^2) ((i+1:ℝ)*t^2) := by
  have hl := growth_between ht hu hi (le_refl _)
  have hh := growth_between ht hu (Nat.zero_le i) hi
  rw [level_end hu] at hl
  rw [level_start hu,Nat.cast_zero] at hh
  constructor <;> linarith only [hl,hh]

theorem size_bound (ht : 0 < t) (hu : Good (D t n) u 0) :
    1 ≤ (n+1:ℝ)*t^2 := by
  have h := (envelope ht hu (le_refl _)).2
  rwa [level_end hu] at h

theorem loss_bound (ht : 0 < t) (hu : Good (D t n) u 0) :
    (1+t)^2 * loss t u ≤ (n+1:ℝ)*(1-t)^2 := by
  unfold loss
  rw [mul_sum]
  have he : (n+1:ℝ)*(1-t)^2 = ∑ _i ∈ range (n+1), (1-t)^2 := by simp
  rw [he]
  refine sum_le_sum fun i hi => ?_
  have hin := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_sub,mul_one,← mul_div_assoc,sub_le_comm]
  apply (le_div_iff₀ (level_pos ht hu hin)).mpr
  linarith only [level_angle ht hu hin]

end
end Theory.KitaevCut.Prefix
