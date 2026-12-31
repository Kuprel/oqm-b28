import HarnackBlock

/-!
# The unweighted single-flip overlap

The observable is the affinity of the ground-state probability
distribution and the same distribution with one bit flipped.
It uses no energy eigenvalue or derivative.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}
open Filter KitaevLimit

def affinity (t : ℝ) (n i : ℕ) :=
  state t t n ⬝ᵥ (bit (n+1) i *ᵥ state t t n)

theorem affinity_pos (ht : 0 < t) (n i : ℕ) : 0 < affinity t n i := by
  have h := arm_positive ht (state_arm ht n)
  have e := Entries.pos (show Entries (bit (n+1) i) from bit_nonneg _ _) (bit_sq _ _) h
  exact Finset.sum_pos (fun j _ => mul_pos (h j) (e j)) Finset.univ_nonempty

theorem affinity_eq (t : ℝ) (n i : ℕ) :
    reading t n i = signed t t n * affinity t n i := rfl

theorem total_upper (ht : 0 < t) (n : ℕ) :
    total t n ≤ (n+1)*t^2 := by
  induction n with
  | zero =>
    obtain ⟨u,s,hu⟩ := exists_arm ht 0
    rw [total,signal_eq ht hu,show singles 0 u = 0 from rfl]
    simp
  | succ n ih =>
    have h := trial ht (le_rfl : (0:ℝ) ≤ 0) ht.le n
    have g := (deficit_bounds ht (le_rfl : (0:ℝ) ≤ 0) n).2
    rw [inserted_end ht,inserted_zero ht,sub_zero] at h
    rw [Nat.cast_succ]
    linarith only [ih,h,mul_nonpos_of_nonneg_of_nonpos ht.le g]

theorem signed_upper (ht : 0 < t) (n : ℕ) :
    signed t t n ^ 2 ≤ (n+2)*t^2 := by
  have h := total_upper ht (n+1)
  rw [total_eq ht (state_arm ht n),Nat.cast_succ] at h
  linarith only [h]

theorem affinity_le (ht : 0 < t) (n i : ℕ) :
    (t*affinity t n i / ratio t^i)^2 ≤ deficit t t n ^ 2 := by
  have hp := ratio_pos ht
  have a := (reading_le ht n i).1
  rw [affinity_eq] at a
  have l := mul_le_mul_of_nonneg_right (signed_lower ht (state_arm ht n)) (affinity_pos ht n i).le
  have m := (div_le_iff₀ (pow_pos hp i)).mpr (by rw [mul_comm (deficit t t n)];exact l.trans a :
      t*affinity t n i ≤ deficit t t n * ratio t^i)
  exact pow_le_pow_left₀ (div_nonneg (mul_pos ht (affinity_pos ht n i)).le (pow_pos hp _).le) m 2

theorem affinity_ge (ht : 0 < t) (n i : ℕ) :
    deficit t t n ^ 2 ≤ (n+2)*t^2 * (ratio t^i * affinity t n i)^2 := by
  have a := (reading_le ht n i).2
  rw [affinity_eq,mul_left_comm] at a
  have e := pow_le_pow_left₀ (deficit_bounds ht ht.le n).1 a 2
  rw [mul_pow] at e
  exact e.trans (mul_le_mul_of_nonneg_right (signed_upper ht n) (sq_nonneg _))

theorem summable_affinity (ht : 0 < t) (hz : bulk t = 0) (j : ℕ → ℕ) :
    Summable (fun n => (t*affinity t n (j n) / ratio t ^ j n)^2) := by
  refine summable_of_sum_range_le (c := 1/2-t^2) (fun n => sq_nonneg _) ?_
  intro m
  exact (Finset.sum_le_sum (fun n _ => affinity_le ht n (j n))).trans
    (sum_squares ht hz (fun _ => t) (fun _ => ⟨ht.le,le_rfl⟩) m).le

theorem sum_affinity (ht : 0 < t) (hz : bulk t = 0) (j : ℕ → ℕ) :
    (∑' n : ℕ, (t*affinity t n (j n) / ratio t ^ j n)^2) ≤ 1/2-t^2 := by
  refine Real.tsum_le_of_sum_range_le (fun n => sq_nonneg _) ?_
  intro m
  exact (Finset.sum_le_sum (fun n _ => affinity_le ht n (j n))).trans
    (sum_squares ht hz (fun _ => t) (fun _ => ⟨ht.le,le_rfl⟩) m).le

end
end Theory.KitaevCut.Harnack
