import PascalFront

/-!
# From a comparison on the first coefficients to the full path mass
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Pascal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

theorem mass_compare (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) (hz : 0 ≤ z) (h : Decay (1-2*α) z) (hK : 1 ≤ K)
    (hr : Rule n k (cutoff k) K) :
    mass α n k ≤ K * mass β n k + z^k * mass (23/50) n k := by
  have ht : 1-2*β ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith [hb.1,hb.2]
  have hs : 1-2*α ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith [ha.1,ha.2]
  have he := (front_bound ht hs (by linarith) hK hr).trans
    (mul_le_mul_of_nonneg_left (front_mu n k ht (cutoff_le k)) (zero_le_one.trans hK))
  have hv := (front_tail n k hz h (cutoff_le k)).trans (add_le_add_left he _)
  rw [front_full ha,front_full hb,show (2:ℝ)/25 = 1-2*(23/50) by norm_num,
    front_full (by constructor <;> norm_num : (23:ℝ)/50 ∈ Ioo 0 (1/2))] at hv
  apply le_of_mul_le_mul_right _ (pow_pos (by positivity : 0 < ((n+3:ℕ):ℝ)) k)
  rwa [add_mul,mul_assoc K,mul_assoc (z^k)]

theorem weight_two (hN : 0 < N) (hx : 0 ≤ x) :
    2^N*x^k + 2^N*x^k ≤ 4^N*x^k := by
  rw [← add_mul,show (4:ℝ) = 2*2 by norm_num,mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx _)
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hN.ne') (by positivity)

theorem root_compare (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) (hz : 0 ≤ z) (h : Decay (1-2*α) z) (hK : 1 ≤ b)
    (hr : Rule n k (cutoff k) (b^k)) (hx : z ≤ x) (hy : b * root β n ≤ x) :
    root α n ^ k ≤ 4^(n+3) * x^k := by
  have hl : (23:ℝ)/50 ∈ Ioo 0 (1/2) := by constructor <;> norm_num
  have h0 := zero_le_one.trans hK
  apply le_trans (mass_bounds ha n k).1
  apply le_trans (mass_compare ha hb hab hz h (one_le_pow₀ hK) hr)
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (mass_bounds hb n k).2 (pow_nonneg h0 k))
    (mul_le_mul_of_nonneg_left (mass_bounds hl n k).2 (pow_nonneg hz k)))
  rw [mul_left_comm (b^k),mul_left_comm (z^k),← mul_pow,← mul_pow z]
  apply le_trans _ (weight_two (by omega : 0 < n+3) (hz.trans hx))
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg h0 (root_nonneg hb n)) hy k)
      (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hz (root_nonneg hl n))
      ((mul_le_of_le_one_right hz (root_le_one hl n)).trans hx) k) (by positivity))

end
end Theory.KitaevPauli.Ring.Pascal
