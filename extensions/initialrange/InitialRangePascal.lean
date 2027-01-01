import WalkGapBound

/-!
# Propagation of a row by a power of one plus the mark variable
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InitialRange
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward WalkGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def coeff (m j : ℕ) : ℝ := (m.choose j : ℝ)

def spread (f : ℕ → ℝ) (m j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), coeff m (j-i) * f i

theorem coeff_nonneg (m j : ℕ) : 0 ≤ coeff m j := Nat.cast_nonneg _

theorem coeff_pos (hj : j ≤ m) : 0 < coeff m j := by
  unfold coeff
  exact_mod_cast Nat.choose_pos hj

theorem coeff_inc (h : m ≤ k) (j : ℕ) : coeff m j ≤ coeff k j := by
  unfold coeff
  exact_mod_cast Nat.choose_le_choose j h

theorem coeff_start (m : ℕ) : coeff m 0 = 1 := by simp [coeff]

theorem pascal (m j : ℕ) : coeff (m+1) (j+1) = coeff m j + coeff m (j+1) := by
  simp [coeff,Nat.choose_succ_succ']

theorem spread_zero (f : ℕ → ℝ) (m : ℕ) : spread f m 0 = f 0 := by
  simp [spread,coeff_start]

theorem spread_start (f : ℕ → ℝ) (j : ℕ) : spread f 0 j = f j := by
  rw [spread,Finset.sum_range_succ]
  have h : ∑ i ∈ Finset.range j, coeff 0 (j-i) * f i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [coeff,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
  rw [h,zero_add,Nat.sub_self,coeff_start,one_mul]

theorem spread_next (f : ℕ → ℝ) (m j : ℕ) :
    spread f (m+1) (j+1) = spread f m (j+1) + spread f m j := by
  unfold spread
  rw [Finset.sum_range_succ _ (j+1),Finset.sum_range_succ _ (j+1),
    Nat.sub_self,coeff_start,coeff_start,add_right_comm _ _ (∑ i ∈ Finset.range (j+1), coeff m (j-i)*f i),
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [show j+1-i=j-i+1 by omega,pascal,add_mul,add_comm]

theorem spread_one (f : ℕ → ℝ) (m : ℕ) :
    spread f (m+2) 1 = spread f m 1 + 2*spread f m 0 := by
  rw [spread_next f (m+1) 0,spread_next f m 0,spread_zero,spread_zero]
  ring

theorem spread_two (f : ℕ → ℝ) (m j : ℕ) :
    spread f (m+2) (j+2) =
      spread f m (j+2) + 2*spread f m (j+1) + spread f m j := by
  rw [spread_next f (m+1) (j+1),spread_next f m (j+1),spread_next f m j]
  ring

end
end Theory.KitaevPauli.Ring.InitialRange
