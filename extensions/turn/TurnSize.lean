import TurnPair

/-!
# Upper bounds on the three positive overlaps
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Turn
open Matrix Filter Set KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q₀ K x y z ε α β : ℝ}

variable {u w : Cube n → ℝ} {v : Cube (n+1) → ℝ}

def weight (n : ℕ) : ℝ := √((n:ℝ)+1)

theorem weight_pos (n : ℕ) : 0 < weight n := Real.sqrt_pos.mpr (by positivity)

theorem weight_sq (n : ℕ) : weight n ^ 2 = (n:ℝ) + 1 := Real.sq_sqrt (by positivity)

theorem unit_parts (hv : Good (D r (n+1)) v 0) :
    kept v ⬝ᵥ kept v + added v ⬝ᵥ added v = 1 := by
  exact (dot_sum (ι := Cube n) v v).symm.trans hv.unit

theorem direction_low (hu : Good (D t n) u 0) (hw : w ⬝ᵥ w ≤ 1) :
    -weight n ≤ (direction n *ᵥ u) ⬝ᵥ w := by
  have b : (((direction n *ᵥ u) ⬝ᵥ w)^2) ≤ q (direction n) u * (w ⬝ᵥ w) := by
    simpa only [q,dotProduct,pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (direction n *ᵥ u) w
  rw [direction_norm,hu.unit,mul_one] at b
  have h := b.trans (mul_le_of_le_one_right (by positivity) hw)
  rw [← weight_sq] at h
  exact (abs_le.mp ((sq_le_sq.mp h).trans_eq (abs_of_pos (weight_pos n)))).1

theorem t_unit (ht : 0 < t) (w : Cube n → ℝ) : (T n *ᵥ w) ⬝ᵥ (T n *ᵥ w) = w ⬝ᵥ w := by
  rw [← symm_dot (site ht n).tsym,mulVec_mulVec,(site ht n).tsq,one_mulVec]

theorem j_nonneg (ht : 0 < t) (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    0 ≤ u ⬝ᵥ (J n *ᵥ added v) := by
  apply Finset.sum_nonneg
  intro i _
  refine mul_nonneg (hu.nonneg i) (Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg ((site ht n).jpos i j) (hv.nonneg (Sum.inr j))

theorem t_nonneg (ht : 0 < t) (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    0 ≤ u ⬝ᵥ (T n *ᵥ kept v) := by
  apply Finset.sum_nonneg
  intro i _
  refine mul_nonneg (hu.nonneg i) (Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg ((site ht n).tpos i j) (hv.nonneg (Sum.inl j))

theorem added_bound (ht : 0 < t) (htr : t < r) (hu : Good (D t n) u 0)
    (hv : Good (D r (n+1)) v 0) :
    r * (u ⬝ᵥ added v) ≤ (r-t) * weight n := by
  have h := direction_low (w := kept v) hu (by linarith [unit_parts hv,dot_self_nonneg (added v)])
  linarith only [gap_pair ht hu hv,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr htr.le)]

theorem other_bound (ht : 0 < t) (htr : t < r) (hu : Good (D t n) u 0)
    (hv : Good (D r (n+1)) v 0) :
    r * (u ⬝ᵥ (T n *ᵥ kept v)) + 2 * (u ⬝ᵥ (J n *ᵥ added v)) ≤
      2*(1+r) * (u ⬝ᵥ added v) + (r-t) * weight n := by
  have h := direction_low (w := T n *ᵥ added v) hu (by
    rw [t_unit ht]
    linarith [unit_parts hv,dot_self_nonneg (kept v)])
  linarith only [t_pair ht (ht.trans htr) hu hv,
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr htr.le)]

end
end Theory.KitaevCut.Turn
