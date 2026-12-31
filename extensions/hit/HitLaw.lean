import HitBridge

/-!
# A probability distribution from the longer excursions
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

def law (α : ℝ) (n j : ℕ) := ((n+3:ℕ):ℝ) * term α n (j+1) / (2*α)^2

theorem law_nn (ha : α ∈ Ioo (0:ℝ) (1/2)) (n j : ℕ) : 0 ≤ law α n j :=
  div_nonneg (mul_nonneg (by positivity) (term_nn ha n (j+1))) (sq_nonneg _)

theorem term_law (ha : α ∈ Ioo (0:ℝ) (1/2)) (n j : ℕ) :
    term α n (j+1) = (2*α)^2/((n+3:ℕ):ℝ) * law α n j := by
  have h := ha.1
  rw [law]
  field_simp

theorem law_pair (ha : α ∈ Ioo (0:ℝ) (1/2)) (n i j : ℕ) :
    (2*α)^2 * law α n (i+j) = inside α n i ⬝ᵥ inside α n j := by
  have h := ha.1
  rw [law,mul_div_cancel₀ _ (by positivity : (2*α)^2 ≠ 0),pair]

theorem law_zero (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : law α n 0 ≤ 1 := by
  have ht := ha.1
  have h := (le_div_iff₀ (by positivity : 0 < ((n+3:ℕ):ℝ))).mp (two_bound ha n)
  rw [law,div_le_iff₀ (by positivity),one_mul,mul_comm]
  exact h

theorem law_sum (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    HasSum (law α n) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (law_nn ha n)]
  have h := (excursion_total ha n).comp (tendsto_add_atTop_nat 1)
  have hh := h.div_const ((2*α)^2/((n+3:ℕ):ℝ))
  have ht := ha.1
  rw [div_self (by positivity)] at hh
  apply hh.congr'
  filter_upwards with k
  simp only [Function.comp_apply,first_long,Finset.sum_range_zero,add_zero,one_pow,one_mul,add_sub_cancel_left]
  rw [Finset.sum_congr (s₂ := Finset.range k) rfl (fun j _ => term_law ha n j),← Finset.mul_sum,
    mul_div_cancel_left₀ _ (by positivity)]

theorem inside_le (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    inside α n k ≤ Kmat α n ^ k *ᵥ inside α n 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [inside_next,pow_succ',← mulVec_mulVec,K_step]
    apply le_trans _ (step_order ha ih)
    intro x
    simp only [mask]
    split
    · exact step_pos ha (inside_nn ha n k) x
    exact le_rfl

theorem law_decay (ha : α ∈ Ioo (0:ℝ) (1/2)) (n j : ℕ) :
    law α n j ≤ root α n ^ j := by
  obtain ⟨u,hu,he⟩ := step_eigen ha n
  have hpow (k : ℕ) : Kmat α n ^ k *ᵥ u = root α n ^ k • u := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,K_step,he,smul_smul,pow_succ]
  have hh := (dotProduct_le_dotProduct_of_nonneg_left (inside_le ha n j) (inside_nn ha n 0)).trans
    (Endpoint.rayleigh hu (entries_pow (K_nn ha n) j) (by rw [transpose_pow,K_symm])
      (hpow j) _)
  rw [← law_pair ha,← law_pair ha,zero_add,zero_add] at hh
  have ht := ha.1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*α)^2)
  refine hh.trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (pow_nonneg (root_nonneg ha n) j) (law_zero ha n)) (sq_nonneg _)

end
end Theory.KitaevPauli.Ring.Hit
