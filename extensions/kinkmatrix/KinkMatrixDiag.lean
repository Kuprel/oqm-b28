import KinkMatrixAlgebra

/-!
# Strict positivity from row sums after subtraction of a square
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkMatrix
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
variable {k l d : ℕ} {b c : ℤ}

def radius (A : ZM n n) (i : Cube n) := total n (fun j => |A i j|)

def strong (A : ZM n n) : Bool :=
  same A (flip A) && every n (fun i => decide (radius A i < 2 * A i i))

def strict (A E : ZM n n) := strong (sub A (gram E))

theorem pair (x y c : ℝ) : 0 ≤ |c| * x^2 + |c| * y^2 + 2 * (x*c*y) := by
  rcases le_total 0 c with h|h
  · rw [abs_of_nonneg h]
    nlinarith only [mul_nonneg h (sq_nonneg (x+y))]
  · rw [abs_of_nonpos h]
    nlinarith only [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (x-y))]

theorem load (A : ZM n n) (x : V n) :
    (∑ i, (radius A i:ℝ)*(x i)^2) =
      ∑ i, ∑ j, |(A i j:ℝ)| * (x i)^2 := by
  simp only [radius,total_eq,Int.cast_sum,Int.cast_abs,Finset.sum_mul]

theorem transfer {A : ZM n n} (hs : A = flip A) (x : V n) :
    (∑ i, (radius A i:ℝ)*(x i)^2) =
      ∑ i, ∑ j, |(A i j:ℝ)| * (x j)^2 := by
  rw [load,Finset.sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by
    rw [show A j i = A i j from congrFun (congrFun hs j) i]))

theorem row (A : ZM n n) (x : V n) (i : Cube n) :
    4*(A i i:ℝ)*x i^2 ≤ ∑ j, (|(A i j:ℝ)| * x i^2 + |(A i j:ℝ)| * x j^2 +
      2 * (x i*(A i j:ℝ)*x j)) := by
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j => |(A i j:ℝ)| * x i^2 + |(A i j:ℝ)| * x j^2 + 2*(x i*(A i j:ℝ)*x j))
    (fun j _ => pair _ _ _) (mem_univ i))
  nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self (A i i:ℝ)) (sq_nonneg (x i))]

theorem lower {A : ZM n n} (hs : A = flip A) (x : V n) :
    2 * ∑ i, (A i i:ℝ) * x i^2 ≤ ∑ i, (radius A i:ℝ) * x i^2 + bil x A x := by
  have h := sum_le_sum (s := univ) (fun i _ => row A x i)
  simp only [Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum] at h
  rw [← load,← transfer hs] at h
  rw [expand]
  simp only [mul_assoc,← Finset.mul_sum]
  linarith only [h]

theorem strong_pos {A : ZM n n} (h : strong A = true)
    (x : V n) (hx : ∃ i, 0 < x i) : 0 < bil x A x := by
  rw [strong,Bool.and_eq_true] at h
  have e (i : Cube n) : (radius A i:ℝ) < 2*(A i i:ℝ) := by
    have h' : radius A i < 2*A i i := of_decide_eq_true (each h.2 i)
    exact_mod_cast h'
  have ht : (∑ i, (radius A i:ℝ) * x i^2) < 2 * ∑ i, (A i i:ℝ) * x i^2 := by
    rw [Finset.mul_sum]
    simp only [← mul_assoc]
    refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (e i).le (sq_nonneg _)) ?_
    obtain ⟨i,hi⟩ := hx
    exact ⟨i,mem_univ _,mul_lt_mul_of_pos_right (e i) (pow_pos hi _)⟩
  linarith only [ht,lower (eq_of h.1) x]

theorem strict_pos {A E : ZM n n} (h : strict A E = true)
    (x : V n) (hx : ∃ i, 0 < x i) : 0 < bil x A x := by
  have e := strong_pos h x hx
  rw [p_sub] at e
  exact (gram_nn E x).trans_lt (sub_pos.mp e)

end
end Theory.KitaevCut.KinkMatrix
