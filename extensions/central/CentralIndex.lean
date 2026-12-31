import CentralPrescribe

/-!
# The binomial mode selects just one coefficient at each size
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def focus (n : ℕ) (x : ℝ) := ⌊((trials n:ℝ)+1)*x⌋₊

theorem index_left (n : ℕ) (hx : 0 ≤ x) :
    (focus n x:ℝ) ≤ (2*(steps n:ℝ)+1)*x := by
  have hl := Nat.floor_le (show 0 ≤ ((trials n:ℝ)+1)*x by positivity)
  simpa only [focus,trials,Nat.cast_mul,Nat.cast_ofNat] using hl

theorem index_right (n : ℕ) (x : ℝ) :
    (2*(steps n:ℝ)+1)*x < focus n x + 1 := by
  simpa only [focus,trials,Nat.cast_mul,Nat.cast_ofNat] using
    (Nat.lt_floor_add_one (((trials n:ℝ)+1)*x))

theorem steps_ge (n : ℕ) : 9 ≤ steps n := by
  exact Nat.pow_le_pow_left (show 3 ≤ n+3 by omega) 2

theorem index_short (n : ℕ) (hx : x ∈ Icc (0:ℝ) (1/12)) : 5 * focus n x ≤ steps n := by
  have ht := index_left n hx.1
  have he : (9:ℝ) ≤ steps n := by exact_mod_cast steps_ge n
  have hb := mul_le_mul_of_nonneg_left hx.2
    (show (0:ℝ) ≤ 2*(steps n:ℝ)+1 by positivity)
  have hl : 5*(focus n x:ℝ) ≤ steps n := by linarith only [he,ht,hb]
  exact_mod_cast hl

theorem index_lt (n : ℕ) (hx : x ∈ Icc (0:ℝ) (1/12)) : focus n x < steps n := by
  have := index_short n hx
  have := steps_ge n
  omega

theorem index_mode (n : ℕ) (hx : x ∈ Icc (0:ℝ) (1/12)) :
    Mode (trials n) (focus n x) x := by
  refine ⟨trials_ge (index_lt n hx).le,?_,?_⟩
  · simpa only [trials,Nat.cast_mul,Nat.cast_ofNat] using index_left n hx.1
  simpa only [trials,Nat.cast_mul,Nat.cast_ofNat] using (index_right n x).le

theorem index_mono (n : ℕ) : Monotone (focus n) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))

end
end Theory.KitaevPauli.Ring.Central
