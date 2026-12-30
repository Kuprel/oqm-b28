import InsetLineEstimate
import InsetIronSound

/-!
# Inner products of rectangular matrices

The two orientations agree with the trace convention used for the
storage remainder. In particular the end matrix acts on the right.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem inner_comm (A B : Matrix I J ℝ) : innerM A B = innerM B A := by
  simp only [innerM,_root_.mul_comm]

theorem inner_diff (A B C : Matrix I J ℝ) :
    innerM (A-B) C = innerM A C - innerM B C := by
  simp only [innerM,Matrix.sub_apply,_root_.sub_mul,Finset.sum_sub_distrib]

theorem inner_scale (c : ℝ) (A B : Matrix I J ℝ) :
    innerM (c • A) B = c * innerM A B := by
  simp only [innerM,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,_root_.mul_assoc]

theorem inner_left (P : Matrix I K ℝ) (A : Matrix I J ℝ) (B : Matrix K J ℝ) :
    innerM A (P*B) = innerM (Pᵀ*A) B := by
  simp only [inner_trace,transpose_mul,Matrix.mul_assoc]

theorem inner_right (P : Matrix J K ℝ) (A : Matrix I K ℝ) (B : Matrix I J ℝ) :
    innerM A (B*P) = innerM (A*Pᵀ) B := by
  rw [inner_trace,inner_trace,transpose_mul,Matrix.mul_assoc,Matrix.trace_mul_comm Pᵀ,
    Matrix.mul_assoc]

theorem move_left (P : Matrix I K ℝ) (B : Matrix K J ℝ) (A : Matrix I J ℝ) :
    innerM (P*B) A = innerM B (Pᵀ*A) := by
  rw [inner_comm,inner_left,inner_comm]

theorem move_right (P : Matrix J K ℝ) (B : Matrix I J ℝ) (A : Matrix I K ℝ) :
    innerM (B*P) A = innerM B (A*Pᵀ) := by
  rw [inner_comm,inner_right,inner_comm]

theorem inner_zero (B : Matrix I J ℝ) : innerM B 0 = 0 := by simp [innerM]

theorem box_linear (A : Matrix I I ℝ) (U : Matrix J J ℝ) (X : Matrix I J ℝ) :
    box A U X = innerM (A * X * U) X := by
  simp only [box,inner_trace,Matrix.mul_assoc]

theorem box_extract (A : Matrix I K ℝ) (B : Matrix L I ℝ) (U : Matrix J J ℝ)
    (M : Matrix K L ℝ) (X : Matrix I J ℝ) :
    box (A*M*B) U X = innerM (A*(M*(B*X))*U) X := by
  simp only [box_linear,Matrix.mul_assoc]

theorem box_follow (P : Matrix K I ℝ) (M : Matrix K K ℝ) (U : Matrix J J ℝ)
    (X : Matrix I J ℝ) :
    box (pull P M) U X = innerM (Pᵀ*(M*(P*X))*U) X :=
  box_extract _ _ _ _ _

theorem inner_diag (X : Matrix I J ℝ) :
    innerM X X = ∑ i, ∑ j, (X i j)^2 := by simp only [innerM,sq]

theorem box_shift (P : Matrix I I ℝ) (V : Matrix K K ℝ)
    (X : Matrix I K ℝ) (W : Matrix I K ℝ) (hp : Pᵀ = P) (hv : Vᵀ = V) :
    box P V (X-W) = box P V X + box P V W - 2 * innerM (P*W*V) X := by
  simp only [box_linear,Matrix.mul_sub,Matrix.sub_mul,inner_diff]
  have hm : innerM (P*X*V) W = innerM (P*W*V) X := by
    rw [move_right,move_left,hp,hv,← Matrix.mul_assoc,inner_comm]
  have hs (A B C : Matrix I K ℝ) : innerM A (B-C) = innerM A B - innerM A C := by
    rw [inner_comm,inner_diff,inner_comm A B,inner_comm A C]
  rw [hs,hs,hm]
  ring

end
end Theory.KitaevCut.Inset.Ends.Line
