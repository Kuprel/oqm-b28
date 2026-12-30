import SusceptibilityBarrier

/-!
# A uniform tail bound for the linear solve

The norm of the part above the kth multiple of the ground vector
decays geometrically, with constants independent of the number of sites.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Susceptibility
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem contraction (ht : 0 < t) (n k : ℕ) :
    excess t n (k+1) ⬝ᵥ excess t n (k+1) ≤
    factor t ^ 2 * (excess t n k ⬝ᵥ excess t n k) := by
  have h := (barrier_low ht (show 0 ≤ excess t n (k+1) from clip_pos _ _)).trans
    ((clip_estimate (barrier_neg ht n) _ _).trans
      (dotProduct_le_dotProduct_of_nonneg_left (barrier_step ht n k) (clip_pos _ _)))
  have a := lower_norm (by positivity) h
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    unit_image (pair_tr n) (pair_sq n)] at a
  rw [factor,div_pow,div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity : 0 < (4*(1+t))^2)).mpr
    (by rw [excess] at *;linarith only [a])

theorem excess_zero (ht : 0 < t) (n : ℕ) : excess t n 0 = potential t n := by
  rw [excess,level,zero_smul]
  ext i
  simp only [clip,Pi.zero_apply,sub_zero]
  exact max_eq_left (potential_pos ht n i)

theorem excess_bound (ht : 0 < t) (n k : ℕ) :
    excess t n k ⬝ᵥ excess t n k ≤ (factor t ^ k/(4*t))^2 := by
  induction k with
  | zero =>
    rw [excess_zero ht,pow_zero,div_pow,one_pow]
    exact (le_div_iff₀ (by positivity : 0 < (4*t)^2)).mpr
      (by rw [mul_comm];exact potential_bound ht n)
  | succ k ih =>
    rw [pow_succ' (factor t) k,mul_div_assoc,mul_pow]
    exact (contraction ht n k).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

theorem unit_dot {ι : Type} [Fintype ι] [DecidableEq ι] {v f : ι → ℝ} (hb : 0 < b)
    (hv : v ⬝ᵥ v = 1) (hf : f ⬝ᵥ f ≤ b^2) : v ⬝ᵥ f ≤ b := by
  have a := dot_self_nonneg (f - b • v)
  simp only [sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,dotProduct_comm f v,hv] at a
  apply (mul_le_mul_iff_right₀ hb).mp
  linarith only [a,hf]

theorem inner_bound (ht : 0 < t) (n k : ℕ) :
    source t n ⬝ᵥ potential t n ≤
      level t k * (source t n ⬝ᵥ u t n) + factor t ^ k/(4*t) := by
  have hf := (factor_range ht).1
  have a := dotProduct_le_dotProduct_of_nonneg_left
    (show potential t n - level t k • u t n ≤ excess t n k from clip_ge _ _) (source_pos ht n)
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul] at a
  exact sub_le_iff_le_add'.mp (a.trans (unit_dot (by positivity)
    (source_unit ht n) (excess_bound ht n k)))

theorem loss_le (ht : 0 < t) (n k : ℕ) :
    loss t n ≤ 4*level t k * deficit t t n + value t n * (factor t ^ k/t) := by
  have a := value_pos ht n
  rw [loss_potential ht,← source_pair ht]
  exact (mul_le_mul_of_nonneg_left (inner_bound ht n k) (by positivity :
    0 ≤ 4*value t n)).trans_eq (by field_simp)


end
end Theory.KitaevCut.Susceptibility
