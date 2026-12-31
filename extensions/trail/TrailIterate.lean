import TrailCover

/-!
# Iteration of the cut bound and the optimal exponential rate
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def budget (α : ℝ) (n m : ℕ) :=
  Real.sqrt (law α n (2*m)) * ((n+3:ℕ):ℝ) / ticket α n

theorem budget_nn (ha : α ∈ Ioo (0:ℝ) (1/2)) (n m : ℕ) : 0 ≤ budget α n m :=
  div_nonneg (by positivity) (ticket_pos ha n).le

theorem iterate (ha : α ∈ Ioo (0:ℝ) (1/2)) (n m k j : ℕ) :
    law α n (m*k+j) ≤ budget α n m ^ k := by
  induction k generalizing j with
  | zero =>
    rw [mul_zero,zero_add,pow_zero]
    exact (law_decay ha n j).trans (pow_le_one₀ (root_nonneg ha n) (root_le_one ha n))
  | succ k ih =>
    have he : (∑ i ∈ Finset.range (n+3), law α n (i+(m*k+j))) ≤
        ((n+3:ℕ):ℝ) * budget α n m ^ k := by
      have hh := Finset.sum_le_sum (s := Finset.range (n+3)) (fun i _ =>
        (show law α n (i+(m*k+j)) ≤ budget α n m ^ k by rw [add_left_comm];exact ih _))
      rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
    rw [show m*(k+1)+j=m+(m*k+j) by ring,pow_succ']
    apply le_of_mul_le_mul_left _ (ticket_pos ha n)
    apply (at_cut ha n m _).trans
    apply le_trans (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
    rw [← mul_assoc,← mul_assoc]
    conv => rhs;lhs;rw [budget,mul_div_cancel₀ _ (ticket_pos ha n).ne']

theorem budget_lower (ha : α ∈ Ioo (0:ℝ) (1/2)) (hm : m ≠ 0)
    (hy : y ∈ Ioo 0 (rate α n)) : y^m ≤ budget α n m := by
  obtain ⟨l,hl⟩ := even_tail ha hy.1.le hy.2
  have ht : l ≤ m*(l+1) := by nlinarith [Nat.one_le_iff_ne_zero.mpr hm]
  have hh := hl _ ht
  rw [show 2*(m*(l+1))=m*(2*(l+1)) by ring,pow_mul] at hh
  have he := iterate ha n m (2*(l+1)) 0
  rw [add_zero] at he
  exact (pow_le_pow_iff_left₀ (pow_nonneg hy.1.le m) (budget_nn ha n m)
    (by omega : 2*(l+1) ≠ 0)).mp (hh.le.trans he)

theorem envelope (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) (hm : m ≠ 0) :
    rate α n ^ m ≤ budget α n m := by
  rcases (rate_mem ha n).1.eq_or_lt with he|he
  · rw [← he,zero_pow hm]
    exact budget_nn ha n m
  have hl : Tendsto (fun y : ℝ => y ^ m) (𝓝[<] rate α n) (𝓝 (rate α n ^ m)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow _
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsLT he] with y hy
  exact budget_lower ha hm hy

theorem law_envelope (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) (hm : m ≠ 0) :
    (rate α n ^ m * ticket α n / ((n+3:ℕ):ℝ))^2 ≤ law α n (2*m) := by
  have h := (le_div_iff₀ (ticket_pos ha n)).mp (envelope ha n hm)
  have hh := (div_le_iff₀ (by positivity : 0 < ((n+3:ℕ):ℝ))).mpr h
  have hx := (rate_order ha n).1
  have ht := ticket_pos ha n
  exact (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (Real.sq_sqrt (law_nn ha n _))

end
end Theory.KitaevPauli.Ring.Trail
