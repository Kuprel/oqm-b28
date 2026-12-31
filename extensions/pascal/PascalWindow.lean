import PascalCap

/-!
# Monotonicity of a truncated negative binomial sum
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Pascal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

open Finset

def partSum (f : ℕ → ℕ) (m : ℕ) (x : ℝ) := ∑ j ∈ range (m+1), x^j * (f j:ℝ)

def window (k m : ℕ) (x : ℝ) := (1-x)^k * partSum (ways k) m x

theorem part_nonneg (f : ℕ → ℕ) (m : ℕ) (hx : 0 ≤ x) :
    0 ≤ partSum f m x := sum_nonneg fun _ _ => by positivity

theorem part_pos (k m : ℕ) (hx : 0 ≤ x) : 0 < partSum (ways k) m x :=
  sum_pos' (fun _ _ => by positivity) ⟨0, by simp, by simp [ways_zero]⟩

theorem zero_window (m : ℕ) (x : ℝ) : window 0 m x = 1 := by
  rw [window,pow_zero,one_mul,partSum,sum_eq_single_of_mem 0 (by simp)]
  · simp [ways_zero]
  intro j _ hj
  rw [ways,Nat.choose_eq_zero_of_lt (by omega : 0+j-1<j)]
  simp

theorem window_step (k m : ℕ) (x : ℝ) :
    window (k+1) (m+1) x =
      (1-x)*window k (m+1) x + x*window (k+1) m x := by
  have he : partSum (ways (k+1)) (m+1) x =
      partSum (ways k) (m+1) x + x*partSum (ways (k+1)) m x := by
    unfold partSum
    rw [sum_range_succ' _ (m+1),sum_range_succ' _ (m+1),mul_sum]
    simp only [ways_zero,pow_zero]
    rw [add_right_comm _ ((1:ℝ)*↑(1:ℕ)),← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun j _ => by rw [ways_add,Nat.cast_add,pow_succ]; ring
  rw [window,window,window,he,pow_succ]
  ring

theorem window_wider (k m : ℕ) (hx : x ∈ Ioo (0:ℝ) 1) :
    window k m x ≤ window k (m+1) x := by
  have hh := hx.1
  have hr := sub_pos.mpr hx.2
  unfold window partSum
  rw [sum_range_succ _ (m+1)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem window_shorter (k m : ℕ) (hx : x ∈ Ioo (0:ℝ) 1) :
    window (k+1) m x ≤ window k m x := by
  induction m with
  | zero =>
    simp [window,partSum,ways_zero,pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hx.2.le) _) (by linarith [hx.1])
  | succ m ih =>
    rw [window_step]
    linarith only [mul_le_mul_of_nonneg_left (ih.trans (window_wider k m hx)) hx.1.le]

theorem window_order (k m : ℕ) (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (hxy : x < y) : window k m y ≤ window k m x := by
  induction k generalizing m with
  | zero => rw [zero_window,zero_window]
  | succ k ih =>
    induction m with
    | zero =>
      simp [window,partSum,ways_zero]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hy.2.le) (sub_le_sub_left hxy.le _) _
    | succ m im =>
      rw [window_step,window_step]
      have w := (window_shorter k m hx).trans (window_wider k m hx)
      linarith only [mul_le_mul_of_nonneg_left (ih (m+1)) (sub_nonneg.mpr hy.2.le),
        mul_le_mul_of_nonneg_left im hy.1.le,mul_le_mul_of_nonneg_left w (sub_nonneg.mpr hxy.le)]

end
end Theory.KitaevPauli.Ring.Pascal
