import CubicSeries

/-!
# A comparison with arbitrary nonnegative weights of infinite sum
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Cubic
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Boundary Susceptibility Amplified
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}
open Descent Propagation

/-- The tolerance can be made arbitrarily small. A zero weight discards a length. -/
def compare (a b : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → ∃ (L : ℝ) (w : ℕ → ℝ), 0 ≤ L ∧ 0 ≤ w ∧ ¬ Summable w ∧
    ∀ᶠ n : ℕ in atTop,
      w n * (loss a n - x) ≤ L * loss b n ^ power b

theorem compare_zero (ha : 0 < a) (hz : bulk a = 0) (b : ℝ) :
    compare a b := by
  intro x hx
  refine ⟨0,reciprocal,le_rfl,fun n => ?_,divergent,?_⟩
  · change (0:ℝ) ≤ 1/((n:ℝ)+1)
    positivity
  filter_upwards [loss_small ha hz hx] with n hn
  rw [zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos _ (sub_nonpos.mpr hn.le)
  unfold reciprocal
  positivity

theorem transfer (ha : 0 < a) (hb : 0 < b) (hz : bulk b = 0)
    (hc : compare a b) : bulk a = 0 := by
  by_contra h
  obtain ⟨y,hy,he⟩ := loss_gap ha ((nonnegative ha).lt_of_ne (Ne.symm h))
  obtain ⟨L,w,_,hw,hdiv,hw'⟩ := hc (y/2) (by positivity)
  apply hdiv
  apply Summable.of_norm_bounded_eventually ((summable_power hb hz).mul_left (L/(y/2)))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hw',he] with n hn hn'
  change ‖w n‖ ≤ L/(y/2) * loss b n ^ power b
  rw [Real.norm_of_nonneg (hw n),div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity : 0 < y/2)).mpr
    ((mul_le_mul_of_nonneg_left (by linarith only [hn'] : y/2 ≤ loss a n - y/2)
      (hw n)).trans hn)

theorem single_iff_weighted
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hd : 0 < d) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔
      ∀ a b : ℝ, rootLimit < a → a < b → b ≤ lastLimit → b-a < d → compare a b := by
  constructor
  · intro h a b ha hab hb _
    have ht := rootLimit_mem.1.trans_lt ha
    exact compare_zero ht ((limit_zero_iff ht).mp
      (limit_interior hp h ht (hab.le.trans hb))) b
  · intro h
    by_contra fail
    obtain ⟨a,b,ha,hab,hb,hg,h1,h2⟩ := nearby_failure hp fail hd
    have ht := rootLimit_mem.1.trans_lt ha
    exact h1.ne' (transfer ht (ht.trans hab) h2 (h a b ha hab hb hg))

theorem transfer_power (ha : 0 < a) (hb : 0 < b) (hz : bulk b = 0)
    (q : ℕ) (L : ℝ) {w : ℕ → ℝ} (hw : 0 ≤ w) (hdiv : ¬ Summable w)
    (he : ∀ᶠ n : ℕ in atTop, w n * loss a n ^ q ≤ L * loss b n ^ power b) :
    bulk a = 0 := by
  by_contra h
  obtain ⟨y,hy,hg⟩ := loss_gap ha ((nonnegative ha).lt_of_ne (Ne.symm h))
  apply hdiv
  apply Summable.of_norm_bounded_eventually ((summable_power hb hz).mul_left (L/y^q))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [he,hg] with n hn hn'
  change ‖w n‖ ≤ L/y^q * loss b n ^ power b
  rw [Real.norm_of_nonneg (hw n),div_mul_eq_mul_div]
  exact (le_div_iff₀ (pow_pos hy q)).mpr
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hn'.le q) (hw n)).trans hn)

theorem single_of_powers
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hd : 0 < d)
    (h : ∀ a b : ℝ, rootLimit < a → a < b → b ≤ lastLimit → b-a < d →
      ∃ (q : ℕ) (L : ℝ), ∀ᶠ n : ℕ in atTop,
        (1 - susceptibility a n) ^ q ≤
          L * ((n:ℝ)+1) * (1 - susceptibility b n) ^ power b) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra fail
  obtain ⟨a,b,ha,hab,hb,hg,h1,h2⟩ := nearby_failure hp fail hd
  obtain ⟨q,L,hL⟩ := h a b ha hab hb hg
  have ht := rootLimit_mem.1.trans_lt ha
  apply h1.ne'
  refine transfer_power ht (ht.trans hab) h2 q L ?_ divergent ?_
  · intro i
    change (0:ℝ) ≤ 1/((i:ℝ)+1)
    positivity
  filter_upwards [hL] with n hn
  simp only [susceptibility_eq,sub_sub_cancel] at hn
  rw [reciprocal,div_mul_eq_mul_div,one_mul]
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by linarith only [hn])

end
end Theory.KitaevCut.Cubic
