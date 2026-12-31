import AmplifiedConstants

/-!
# Summing the losses over chain lengths

The comparison with the energy increment gives a bound on each
partial sum. Positive density would instead force a uniform lower
bound on all sufficiently late summands.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Amplified
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem square_lower (ht : 0 < t) (n : ℕ) : t ^ 2 ≤ total t n := by
  exact pow_le_pow_left₀ ht.le (le_mul_of_one_le_right ht.le (signal_ge ht n)) _

theorem block_increment (ht : 1/8 ≤ t) (n m : ℕ) :
    ∑ i ∈ Finset.range m, (loss t (n+i) / 20) ^ 26 ≤
      total t (n+m) - total t n := by
  refine (Finset.sum_le_sum (s := Finset.range m)
    (fun i _ => increment ht (n+i))).trans_eq ?_
  simpa only [Nat.add_assoc,Nat.add_zero] using
    (Finset.sum_range_sub (fun i => total t (n+i)) m)

theorem block (ht : 1/8 ≤ t) (n m : ℕ) :
    ∑ i ∈ Finset.range m, (loss t (n+i) / 20) ^ 26 ≤
      m * Descent.limit t + error t := by
  have hp : 0 < t := by linarith
  have h := (abs_le.mp (block_error hp n m)).2
  linarith only [block_increment ht n m,h]

theorem partial_zero (ht : 1/8 ≤ t) (hz : bulk t = 0) (m : ℕ) :
    ∑ i ∈ Finset.range m, (loss t i / 20) ^ 26 < 1/2 - t^2 := by
  have hp : 0 < t := by linarith
  have h := block_increment ht 0 m
  simp only [Nat.zero_add] at h
  linarith only [h,total_bounded hp hz m,square_lower hp 0]

theorem normalized_bound (ht : 1/8 ≤ t) (hz : bulk t = 0) :
    ∑' i : ℕ, (loss t i / 20) ^ 26 ≤ 1/2 - t^2 := by
  have hp : 0 < t := by linarith
  exact Real.tsum_le_of_sum_range_le (fun i =>
    pow_nonneg (div_nonneg (loss_range hp i).1 (by norm_num)) _) fun m =>
      (partial_zero ht hz m).le

theorem series_control (ht : 0 < t) (hz : bulk t = 0) (hc : 0 < c)
    (hf : ∀ n, (loss t n / c) ^ m ≤ total t (n+1) - total t n) :
    Summable (fun n => loss t n ^ m) := by
  have hh : Summable (fun n => (loss t n / c) ^ m) := by
    refine summable_of_sum_range_le (c := 1/2 - total t 0)
      (fun n => pow_nonneg (div_nonneg (loss_range ht n).1 hc.le) _) ?_
    intro N
    have a := Finset.sum_le_sum (s := Finset.range N) (fun n _ => hf n)
    rw [Finset.sum_range_sub] at a
    exact a.trans (sub_le_sub (total_bounded ht hz N).le le_rfl)
  simpa only [← mul_pow,div_mul_cancel₀ _ hc.ne'] using hh.mul_right (c ^ m)

theorem zero_of_summable (ht : 0 < t) (h : Summable (fun n => loss t n ^ m)) :
    bulk t = 0 := by
  by_contra hz
  obtain ⟨x,hx,he⟩ := loss_gap ht
    (lt_of_le_of_ne (Propagation.nonnegative ht) (Ne.symm hz))
  obtain ⟨n,hn,hs⟩ := (he.and ((tendsto_order.mp h.tendsto_atTop_zero).2 _
    (pow_pos hx m))).exists
  exact hs.not_ge (pow_le_pow_left₀ hx.le hn.le _)

theorem zero_iff_summable (ht : 1/8 ≤ t) :
    bulk t = 0 ↔ Summable (fun n => (1 - susceptibility t n) ^ 26) := by
  simp only [susceptibility_eq,sub_sub_cancel]
  have hp : 0 < t := by linarith
  exact ⟨fun h => series_control hp h (by norm_num : (0:ℝ) < 20) (increment ht),
    zero_of_summable hp⟩


theorem summable_of_rate (ht : 0 < t) (ha : 0 < a) (hb : 0 < 1+2*t-a)
    (hm : growth t * rate t a ^ m ≤ 1) (hz : bulk t = 0) :
    Summable (fun n => loss t n ^ ((m+1)*2)) := by
  have hp := cap_pos ht ha.le hb
  apply series_control ht hz (show 0 < 1+cap t a by positivity)
  intro n
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (div_nonneg (loss_range ht n).1 (by positivity)) _)
    (absorb_power ht ha hb le_rfl hm n) 2).trans (deficit_sq ht ht.le le_rfl n)

theorem exists_rate (ht : 0 < t) :
    ∃ m : ℕ, growth t * rate t (boost t) ^ m ≤ 1 := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (growth_pos ht))
    (rate_lt_one ht (boost_pos ht))
  exact ⟨m,by rw [mul_comm];exact ((lt_div_iff₀ (growth_pos ht)).mp hm).le⟩

theorem some_power (ht : 0 < t) :
    bulk t = 0 ↔ ∃ p : ℕ, Summable (fun n => (1 - susceptibility t n) ^ p) := by
  simp only [susceptibility_eq,sub_sub_cancel]
  constructor
  · intro hz
    obtain ⟨m,hm⟩ := exists_rate ht
    exact ⟨_,summable_of_rate ht (boost_pos ht) (boost_gap ht) hm hz⟩
  · rintro ⟨m,h⟩
    exact zero_of_summable ht h

end
end Theory.KitaevCut.Amplified
