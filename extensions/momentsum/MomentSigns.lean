import MomentPoly
import SpliceInterval

/-!
# One sign separation is sufficient at arbitrarily large sizes
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.InverseMoment
open Splice Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
variable {a b x y z k p : ℝ}

def Split (P : Polynomial ℤ) : Prop :=
  ∃ c : ℕ, (∀ i < c, P.coeff i ≤ 0) ∧ (∀ i ≥ c, 0 ≤ P.coeff i)

theorem scale_term (a : ℤ) (i c : ℕ) (ha : i < c → a ≤ 0)
    (hb : c ≤ i → 0 ≤ a) (hx : 0 < x) (hr : 1 ≤ r) :
    r^c * (a * x^i) ≤ a * (r*x)^i := by
  rw [mul_pow,← mul_assoc,← mul_assoc,mul_comm _ (a:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases lt_or_ge i c with h|h
  · exact mul_le_mul_of_nonpos_left (pow_le_pow_right₀ hr h.le) (by exact_mod_cast ha h)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr h) (by exact_mod_cast hb h)

theorem split_scale {P : Polynomial ℤ} (h : Split P) (hx : 0 < x) (hxy : x ≤ y) :
    ∃ k : ℝ, 1 ≤ k ∧ k * evaluate x P ≤ evaluate y P := by
  obtain ⟨c,ha,hb⟩ := h
  have hr : 1 ≤ y/x := (one_le_div hx).2 hxy
  have hh : (y/x)^c * evaluate x P ≤ evaluate (y/x*x) P := by
    simp only [evaluate,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_eq_sum,
      Polynomial.sum_def,Int.coe_castRingHom,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      scale_term (P.coeff i) i c (ha i) (hb i) hx hr
  rw [div_mul_cancel₀ _ hx.ne'] at hh
  exact ⟨_,one_le_pow₀ hr,hh⟩

theorem split_order {P : Polynomial ℤ} (h : Split P) (hx : 0 < x) (hxy : x ≤ y)
    (hp : 0 ≤ evaluate x P) : 0 ≤ evaluate y P := by
  obtain ⟨k,hk,hh⟩ := split_scale h hx hxy
  exact le_trans (mul_nonneg (zero_le_one.trans hk) hp) hh

theorem split_strict {P : Polynomial ℤ} (h : Split P) (hx : 0 < x) (hxy : x ≤ y)
    (hp : 0 < evaluate x P) : 0 < evaluate y P := by
  obtain ⟨k,hk,hh⟩ := split_scale h hx hxy
  exact lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hk) hp) hh

theorem positive_iff (ht : 0 < t) :
    0 < bulk t ↔ ∃ n, 0 ≤ evaluate t (test n) := by
  simp only [eval_test,obstruction_iff ht]

theorem zero_iff (ht : 0 < t) :
    bulk t = 0 ↔ ∀ n, evaluate t (test n) < 0 := by
  have ha : 1/(2+t) ∈ Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+t)).mpr (by linarith)⟩
  rw [le_antisymm_iff, and_iff_left (show 0 ≤ bulk t from density_nonneg ha),
    ← not_lt,positive_iff ht]
  push Not
  rfl

theorem transfer (hx : 0 < x) (hxy : x ≤ y) (hy : bulk y = 0)
    (h : ∀ N : ℕ, ∃ n ≥ N, Split (test n)) : bulk x = 0 := by
  have ha : 1/(2+x) ∈ Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+x)).mpr (by linarith)⟩
  rcases (show 0 ≤ bulk x from density_nonneg ha).eq_or_lt with h₀|h₀
  · exact h₀.symm
  obtain ⟨N,hN⟩ := test_eventual hx h₀
  obtain ⟨n,hn,hs⟩ := h N
  have hp : 0 ≤ evaluate x (test n) := by rw [eval_test]; exact (hN n hn).le
  exact False.elim (((zero_iff (hx.trans_le hxy)).mp hy n).not_ge (split_order hs hx hxy hp))

theorem single_of_split
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ N : ℕ, ∃ n ≥ N, Split (test n)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_tail hp
  intro e t he het ht
  have hz := transfer he (het.le.trans ht) lastLimit_zero h
  obtain ⟨K,hK,hc⟩ := compare_zero he (he.trans het) hz
  exact ⟨K,hK,fun n => ⟨n,le_rfl,hc n⟩⟩

end
end Theory.KitaevCut.InverseMoment
