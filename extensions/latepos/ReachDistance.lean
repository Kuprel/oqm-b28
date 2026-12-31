import ReachAmount

/-!
# The comparison starts with a positive margin of order the square root of the cut length
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Reach
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y u : Vec n}

theorem from_vac (ht : 0 < t) (x : Vec n) (k : ℕ) :
    steps t n k ⬝ᵥ x = (walk n t ^ k *ᵥ x) (vac n) := by
  have hs : (walk n t ^ k)ᵀ = walk n t ^ k := by rw [transpose_pow,walk_symm ht n]
  rw [steps,← symm_dot hs,PinRow.empty,single_dotProduct,one_mul]

theorem drift_difference (ht : 0 < t) (hu : Good (D t n) u 0) (k : ℕ) :
    scale n t ^ k * (scale n t * (flow t k u - flow t (k+1) u)) =
      steps t n k ⬝ᵥ (drift (walk n t) *ᵥ u) := by
  rw [drift,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,mode ht hu,mulVec_smul,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,symm_dot (walk_symm ht n),← step_succ,
    from_vac ht,from_vac ht,flow,flow,inv_pow,inv_pow,pow_succ]
  have he := (scale_pos ht n).ne'
  field_simp

theorem drop_le (ht : 0 < t) (hu : Good (D t n) u 0) (k : ℕ) :
    scale n t * (flow t k u - flow t (k+1) u) ≤ (64*k+8*t)*u (vac n) := by
  have h := drift_lower ht hu k
  rw [← drift_difference ht hu,steps_ground ht hu] at h
  rw [← mul_le_mul_iff_right₀ (pow_pos (scale_pos ht n) k)]
  exact h.trans_eq (by ring)

theorem start_bound (ht : 0 < t) (hu : Good (D t n) u 0) (m : ℕ) :
    (scale n t - (32*m*((m:ℝ)-1) + 8*t*m))*u (vac n) ≤ scale n t * flow t m u := by
  induction m with
  | zero => rw [flow_zero,Nat.cast_zero];exact le_of_eq (by ring)
  | succ m ih =>
    rw [Nat.cast_succ]
    linarith only [ih,drop_le ht hu m]

theorem start_pos (ht : 0 < t) (ht1 : t ≤ 1) (hu : Good (D t n) u 0)
    (hm : 8*m^2 ≤ n) : 0 < flow t m u := by
  have hs : 4*(n:ℝ) < scale n t := by
    rw [scale_eq]
    nlinarith only [sq_nonneg (t-1),show 0 ≤ (n:ℝ)*t by positivity,
      show 0 ≤ (n:ℝ)*t^2 by positivity]
  have hm' : 8*(m:ℝ)^2 ≤ n := by exact_mod_cast hm
  have hh : 0 < scale n t - (32*m*((m:ℝ)-1) + 8*t*m) := by
    linarith only [hs,hm',mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg (α:=ℝ) m),
      (Nat.cast_nonneg (α:=ℝ) m)]
  have hv := hu.pos (site ht n).neg (site ht n).conn (vac n)
  exact pos_of_mul_pos_right ((mul_pos hh hv).trans_le (start_bound ht hu m))
    (scale_pos ht n).le

end
end Theory.KitaevCut.Reach
