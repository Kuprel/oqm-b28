import FrontMirrorPair

/-!
# The signed derivative as a sum of partial charge averages
-/

set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Theory.KitaevCut.FrontMirror
open ReflectCut Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization Prefix
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ}

def value (t : ℝ) (x : V n) (i : ℕ) := x ⬝ᵥ part t x i

def total (t : ℝ) (x : V n) := ∑ i ∈ range (n+1), value t x i

variable {u : V n}

theorem pair (t : ℝ) (h : i ≤ n) (x : V n) :
    value t (walsh n x) (n-i) + value t x i =
    x ⬝ᵥ (D t n *ᵥ x) + (1+t) * (x ⬝ᵥ axis x i) := by
  have e := ReflectCut.iso x (part t x i)
  rw [turn_part t h,back,dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    ← turn_axis h,← wD t x,ReflectCut.iso,ReflectCut.iso] at e
  unfold value
  linarith

theorem reflected (t : ℝ) (x : V n) :
    total t (walsh n x) + total t x =
    ((n:ℝ)+1) * (x ⬝ᵥ (D t n *ᵥ x)) + (1+t) * (x ⬝ᵥ (direction n *ᵥ x)) := by
  unfold total
  rw [← sum_range_reflect (value t (walsh n x)) (n+1),← sum_add_distrib]
  have g (i : ℕ) (hi : i ∈ range (n+1)) :
      value t (walsh n x) (n+1-1-i) + value t x i =
      x ⬝ᵥ (D t n *ᵥ x) + (1+t) * (x ⬝ᵥ axis x i) := by
    rw [Nat.add_sub_cancel]
    exact pair t (Nat.le_of_lt_succ (mem_range.mp hi)) x
  rw [sum_congr rfl g,sum_add_distrib,← mul_sum,signal,sum_const,card_range,nsmul_eq_mul]
  push_cast
  rfl

theorem signed (ht : 0 < t) (hu : Good (D t n) u s) :
    2 * total t u =
    ((n:ℝ)+1) * s + (1+t) * (u ⬝ᵥ (direction n *ᵥ u)) := by
  have e := reflected t u
  rw [fixed ht hu,hu.eig,dotProduct_smul,smul_eq_mul,hu.unit,mul_one] at e
  rwa [two_mul]

theorem root (ht : 0 < t) (hu : Good (D t n) u 0) :
    2 * total t u = (1+t) * (u ⬝ᵥ (direction n *ᵥ u)) := by
  simpa only [mul_zero,zero_add] using signed ht hu

end
end Theory.KitaevCut.FrontMirror
