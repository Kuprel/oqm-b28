import CrowdingCurvature

/-!
# Bounding the contribution of any one mark count
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Crowding
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

open Polynomial

theorem put_nonnegative (ht : 0 ≤ t) (P : ℕ[X]) : 0 ≤ put t P := by
  change 0 ≤ eval₂ (Nat.castRingHom ℝ) t P
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_self P.natDegree)]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _)

theorem repeat_sum (A : Count n) (x y : Colors n)
    (h : ∀ i, put t (x i) ≤ (k:ℝ)*put t (y i)) (i : Cube n) :
    put t (times A x i) ≤ (k:ℝ)*put t (times A y i) := by
  simp only [times,map_sum,map_mul,put_C,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _)

theorem forward_le (ht : 0 ≤ t) (x : Colors n) (i : Cube n) :
    2 * put t (times (copies n) x i) ≤ put t (times (PinRow.marked n) x i) := by
  simp only [times,map_sum,map_mul,put_C,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (put_nonnegative ht _)
  change 2 * realOf (copies n) i j ≤ realOf (PinRow.marked n) i j
  rw [read_copies,paint_split,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,transpose_apply]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (forward_nonneg n j i)) (by norm_num)

theorem pick_le (ht : 0 ≤ t) (n k : ℕ) (i : Cube n) :
    put t (pick n k i) ≤ (k:ℝ)*put t (half n k i) := by
  induction k generalizing i with
  | zero => simp [pick]
  | succ k ih =>
    simp only [pick,half,map_add,map_mul,put_X,map_ofNat,Nat.cast_add,Nat.cast_one]
    linarith only [repeat_sum (natural n) _ _ ih i,
      mul_le_mul_of_nonneg_left (repeat_sum (PinRow.marked n) _ _ ih i) ht,
      mul_le_mul_of_nonneg_left (forward_le ht (half n k) i) ht,
      put_nonnegative ht (times (natural n) (half n k) i)]

theorem total_le (ht : 0 ≤ t) (n k : ℕ) :
    put t (chosenEmpty n k) ≤ (k:ℝ)*put t (bothStarts n k) := by
  rw [chosenEmpty,bothStarts,map_mul,map_mul,mul_left_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_left (pick_le ht n k _) (put_nonnegative ht _)

theorem term_le (ht : 0 ≤ t) (hi : i ≤ 2*k) :
    ((chosenEmpty n k).coeff i:ℝ) * t^i ≤ (k:ℝ)*put t (bothStarts n k) := by
  apply le_trans _ (total_le ht n k)
  change _ ≤ eval₂ (Nat.castRingHom ℝ) t _
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (empty_degree n k))]
  exact Finset.single_le_sum (f := fun j => ((chosenEmpty n k).coeff j:ℝ) * t^j)
    (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hi))

end
end Theory.KitaevCut.Crowding
