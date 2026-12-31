import AmplifiedSeries

/-!
# A comparison on a subset of the lengths

At a return to positive density, the inequality allowing a factor
linear in the length can hold only on a set whose reciprocals sum
to a finite number.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Amplified
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

noncomputable def degree (t : ℝ) : ℕ :=
  if 1/8 ≤ t then 26
  else if ht : 0 < t then (Nat.find (exists_rate ht) + 1) * 2 else 2

theorem degree_pos (t : ℝ) : 0 < degree t := by
  unfold degree
  split
  · norm_num
  · split <;> positivity

theorem degree_eq (ht : 1/8 ≤ t) : degree t = 26 := by
  rw [degree,ite_eq_left ht]

theorem summable_loss (ht : 0 < t) (hz : bulk t = 0) :
    Summable (fun n => loss t n ^ degree t) := by
  by_cases h : 1/8 ≤ t
  · rw [degree_eq h]
    exact series_control ht hz (by norm_num : (0:ℝ) < 20) (increment h)
  · rw [degree,ite_eq_right h,dite_eq_left ht]
    exact summable_of_rate ht (boost_pos ht) (boost_gap ht) (Nat.find_spec (exists_rate ht)) hz

def reciprocal (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem divergent : ¬ Summable reciprocal := by
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simp only [Nat.cast_add,Nat.cast_one]
  exact h

def accepted (a b K x : ℝ) (n : ℕ) : ℝ :=
  if loss a n ^ degree b ≤ x + K * ((n:ℝ)+1) * loss b n ^ degree b then
    reciprocal n else 0

theorem finite_weight (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < bulk a) (hz : bulk b = 0) :
    ∃ x : ℝ, 0 < x ∧ ∀ K : ℝ, 0 ≤ K → Summable (accepted a b K x) := by
  obtain ⟨y,hy,he⟩ := loss_gap ha hp
  let x := y ^ degree b / 2
  have hx : 0 < x := by unfold x; positivity
  refine ⟨x,hx,fun K hK => ?_⟩
  apply Summable.of_norm_bounded_eventually ((summable_loss hb hz).mul_left (K/x))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [he] with n hn
  have hn' : 0 < (n:ℝ)+1 := by positivity
  rw [accepted]
  split
  next h =>
    have h1 := (pow_le_pow_left₀ hy.le hn.le (degree b)).trans h
    have h2 : x ≤ K * ((n:ℝ)+1) * loss b n ^ degree b := by
      unfold x at *
      linarith only [h1]
    rw [Real.norm_of_nonneg (show 0 ≤ reciprocal n by unfold reciprocal; positivity)]
    unfold reciprocal
    rw [div_mul_eq_mul_div]
    exact (div_le_div_iff₀ hn' hx).mpr (by linarith only [h2])
  next =>
    rw [norm_zero]
    exact mul_nonneg (div_nonneg hK hx.le) (pow_nonneg (loss_range hb n).1 _)

theorem divergent_of_eventual {f : ℕ → ℝ} (h : ∀ᶠ n in atTop, f n = reciprocal n) :
    ¬ Summable f := by
  intro hs
  apply divergent
  apply hs.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with n hn
  rw [hn,Real.norm_of_nonneg (show 0 ≤ reciprocal n by unfold reciprocal; positivity)]


theorem infinite_weight (ha : 0 < a) (hz : bulk a = 0) (b : ℝ) (hx : 0 < x) :
    ¬ Summable (accepted a b 0 x) := by
  apply divergent_of_eventual
  filter_upwards [loss_small ha hz hx] with n hn
  have hl := loss_range ha n
  have h : loss a n ^ degree b ≤ loss a n ^ 1 :=
    pow_le_pow_of_le_one hl.1 hl.2 (degree_pos b)
  rw [pow_one] at h
  rw [accepted,ite_eq_left]
  simpa only [zero_mul,add_zero] using h.trans hn.le

theorem harmonic_tails (ha : 0 < a) (hb : 0 < b) (hp : 0 < bulk a) (hz : bulk b = 0)
    (K : ℝ) (hK : 0 ≤ K) (N : ℕ) :
    ∃ n ≥ N, K * ((n:ℝ)+1) * loss b n ^ degree b < loss a n ^ degree b := by
  obtain ⟨x,hx,h⟩ := finite_weight ha hb hp hz
  by_contra! h'
  apply divergent_of_eventual (f := accepted a b K x) _ (h K hK)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [accepted,ite_eq_left]
  exact (h' n hn).trans (le_add_of_nonneg_left hx.le)


end
end Theory.KitaevCut.Amplified
