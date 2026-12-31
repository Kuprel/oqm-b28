import StepGainStep

/-!
# Bounds at every length and a uniform separation at positive density
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.StepGain
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Splice Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem gain_le (ht : 0 < t) (n : ℕ) : gain t n ≤ 1 := by
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  obtain ⟨v,r,hv⟩ := exists_arm ht (n+1)
  have h : 0 ≤ u ⬝ᵥ (T n *ᵥ second v) := by
    apply sum_nonneg
    intro i _
    refine mul_nonneg (hu.nonneg i) (sum_nonneg fun j _ => ?_)
    exact mul_nonneg ((site ht n).tpos i j) (hv.nonneg (Sum.inr j))
  rw [gain_eq ht hu hv]
  exact sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) h)
    (mul_pos ht (overlaps ht hu hv).1).le)

theorem start (ht : 0 < t) : signal t 0 = 1 := by
  obtain ⟨_,_,h⟩ := exists_arm ht 0
  rw [signal_eq ht h]
  simp [singles]

theorem size_bound (ht : 0 < t) (n : ℕ) : signal t n ^ 2 ≤ (n:ℝ) + 1 := by
  induction n with
  | zero => simp [start ht]
  | succ n ih =>
    have h := gain_le ht n
    rw [gain] at h
    push_cast
    linarith only [h,ih]

theorem weight_bound (ht : 0 < t) (n : ℕ) :
    signal t n ≤ weight n ∧ signal t (n+1) ≤ 2 * weight n := by
  have h := size_bound ht (n+1)
  push_cast at h
  have hf := weight_pos n
  have hn : 0 ≤ (n:ℝ) := by positivity
  constructor
  · apply le_of_sq_le_sq _ hf.le
    rw [weight_sq]
    exact size_bound ht n
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,weight_sq]
    linarith only [h,hn]

theorem gain_bound (ht : 0 < t) (n : ℕ) :
    gain t n ≤ 3 * weight n * inc t n := by
  obtain ⟨h,k⟩ := weight_bound ht n
  rw [factor,mul_comm _ (inc t n)]
  exact mul_le_mul_of_nonneg_left (by linarith only [h,k]) (inc_pos ht n).le

theorem separated (ht : 0 < t) (hb : 0 < bulk t) :
    ∃ k > 0, ∀ᶠ n in atTop, k < gain t n := by
  obtain ⟨k,hk,h⟩ := uniform_gap ht hb
  refine ⟨k^2,by positivity,?_⟩
  filter_upwards [h] with n hn
  have hi := (lt_div_iff₀ ht).mp (hn t ⟨ht,le_rfl⟩)
  have hsq := (pow_lt_pow_left₀ hi (mul_pos hk ht).le (by decide : 2 ≠ 0)).trans_le
    (deficit_sq ht ht.le le_rfl n)
  rw [mul_pow,← energy,mul_comm (t^2)] at hsq
  exact lt_of_mul_lt_mul_right hsq (by positivity)

theorem separated_inc (ht : 0 < t) (hb : 0 < bulk t) :
    ∃ k > 0, ∀ᶠ n in atTop, k < weight n * inc t n := by
  obtain ⟨k,hk,h⟩ := separated ht hb
  refine ⟨k/3,by positivity,?_⟩
  filter_upwards [h] with n hn
  linarith only [hn,gain_bound ht n]

end
end Theory.KitaevCut.StepGain
