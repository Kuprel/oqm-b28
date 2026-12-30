import InsetJointPacking

/-!
# Geometric weights when both runs contribute

At the right end, reverse the order inside each interval as well as
the order of all output positions.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

variable {z d : ℝ}

theorem assign {m n k : ℕ} (hz : ratio ≤ z) (hz1 : z ≤ 1) (h : n ≤ m + (k+1)) :
    (z^2)^m * (ratio^2)^(k+1) ≤ (z^2)^n := by
  have ht := pow_le_pow_left₀ ratio_pos.le hz 2
  have h2 := pow_le_one₀ (n := 2) (ratio_pos.le.trans hz) hz1
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ht (k+1))
    (pow_nonneg (sq_nonneg z) m)).trans
  rw [← pow_add]
  exact pow_le_pow_of_le_one (sq_nonneg _) h2 h

theorem pack_left (w : Word) (hz : ratio ≤ z) (hz1 : z ≤ 1) :
    ∑ p ∈ eligible w, (z^2)^p.1.length * weight (width p) ≤
    ∑ i ∈ range (w.length+1), (z^2)^i := by
  apply le_trans _ (packed w (fun i => (z^2)^i) (fun _ => by positivity))
  refine sum_le_sum fun p _ => ?_
  rw [weight,Finset.mul_sum]
  refine sum_le_sum fun k _ => assign hz hz1 ?_
  unfold beginAt
  omega

theorem pack_right (w : Word) (hz : ratio ≤ z) (hz1 : z ≤ 1) :
    ∑ p ∈ eligible w, (z^2)^p.2.length * weight (width p) ≤
    ∑ i ∈ range (w.length+1), (z^2)^i := by
  rw [← reverse_sum (fun i => (z^2)^i)]
  apply le_trans _ (packed w (fun i => (z^2)^(w.length-i)) (fun _ => by positivity))
  refine sum_le_sum fun p hp => ?_
  rw [weight,Finset.mul_sum,← reverse_sum (fun i => (z^2)^(w.length-(beginAt p+i))) (width p+1)]
  refine sum_le_sum fun k _ => assign hz hz1 ?_
  have := lengths hp
  unfold beginAt width
  omega

end
end Theory.KitaevCut.Inset.Joint
