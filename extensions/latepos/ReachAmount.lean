import ReachDrift

/-!
# Summing the local bounds at every site
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Reach
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y u v : Vec n}

theorem charge_rate (ht : 0 < t) (n : ℕ) :
    (n:ℝ)*(8+4*t) ≤ 2*scale n t := by
  rw [scale_eq]
  nlinarith only [show (0:ℝ) ≤ n by positivity,sq_nonneg (t-1),
    show 0 ≤ (n:ℝ)*t by positivity,show 0 ≤ (n:ℝ)*t^2 by positivity]

theorem select_dot (x y : Vec n) (i : ℕ) :
    x ⬝ᵥ selectAt i y = selectAt i x ⬝ᵥ y := by
  unfold dotProduct
  apply sum_congr rfl
  intro a _
  simp only [selectAt]
  ring

theorem four_cost (ht : 0 < t) (hu : Good (D t n) u 0) (i k : ℕ) :
    scale n t * (steps t n k ⬝ᵥ selectAt i (four i u)) ≤
      4*(8+4*t)*k*(steps t n k ⬝ᵥ u) := by
  have h := self_under (ground_cone ht hu)
  rw [select_dot,four,dotProduct_add,dotProduct_add,dotProduct_add]
  linarith only [exposure ht hu i k (h.bit i),exposure ht hu i k ((h.pair (i+1)).bit i),
    exposure ht hu i k (h.bit (i+1)),exposure ht hu i k (h.bit (i+2))]

theorem total_cost (ht : 0 < t) (hu : Good (D t n) u 0) (k : ℕ) :
    steps t n k ⬝ᵥ localSum u ≤ 8*k*(steps t n k ⬝ᵥ u) := by
  have hc := scale_pos ht n
  have hp : 0 ≤ steps t n k ⬝ᵥ u := (steps_cone ht n k).2.dot (ground_cone ht hu).2
  rw [← mul_le_mul_iff_right₀ hc,localSum,dotProduct_sum,Finset.mul_sum]
  calc
    _ ≤ ∑ _i ∈ range n, 4*(8+4*t)*k*(steps t n k ⬝ᵥ u) :=
      sum_le_sum (fun i _ => four_cost ht hu i k)
    _ = ((n:ℝ)*(8+4*t))*(4*k*(steps t n k ⬝ᵥ u)) := by
      rw [sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ (2*scale n t)*(4*k*(steps t n k ⬝ᵥ u)) :=
      mul_le_mul_of_nonneg_right (charge_rate ht n) (by positivity)
    _ = _ := by ring

theorem drift_lower (ht : 0 < t) (hu : Good (D t n) u 0) (k : ℕ) :
    steps t n k ⬝ᵥ (drift (walk n t) *ᵥ u) ≤
      (64*k+8*t)*(steps t n k ⬝ᵥ u) := by
  have hv := steps_cone ht n k
  have h := (self_under (ground_cone ht hu)).bit 0 |>.test hv.2
  have he := dot_le_of_point (fun a =>
    (le_abs_self _).trans (drift_abs ht (show 0 ≤ u from hu.nonneg) a)) hv.1
  rw [dotProduct_comm _ (steps t n k),dotProduct_comm _ (steps t n k),
    dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_add,smul_eq_mul,smul_eq_mul] at he
  linarith only [he,total_cost ht hu k,mul_le_mul_of_nonneg_left h ht.le]

end
end Theory.KitaevCut.Reach
