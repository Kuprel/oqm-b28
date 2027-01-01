import GreenPowerColumn

/-!
# One change of sign for the scalar polynomial
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenPower
open UnsolvedTargets Single GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {m k : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

/-- A scalar expansion. Only equality on the positive half-line is needed. -/
def Change (f : ℝ → ℝ) : Prop :=
  ∃ (m r : ℕ) (q : ℕ → ℝ), (∀ x : ℝ, 0 < x → f x = Green.poly m q x) ∧
    (∀ j < r, 0 ≤ q j) ∧ (∀ j, r < j → q j ≤ 0)

theorem scale {i j : ℕ} (ha : 0 ≤ a) (hab : a ≤ b) (hij : i ≤ j) :
    b^i * a^j ≤ a^i * b^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add,pow_add]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab k)
    (mul_nonneg (pow_nonneg ha i) (pow_nonneg (ha.trans hab) i))
  linarith only [h]

theorem Change.transfer {f : ℝ → ℝ} (h : Change f)
    (ha : 0 < a) (hab : a ≤ b) (hb : 0 ≤ f b) : 0 ≤ f a := by
  obtain ⟨m,r,q,he,hl,hr⟩ := h
  have hcomp : f b * a^r ≤ f a * b^r := by
    rw [he _ (ha.trans_le hab),he _ ha,Green.poly,Green.poly,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc,mul_assoc]
    rcases lt_trichotomy j r with hj|hj|hj
    · exact mul_le_mul_of_nonneg_left (scale ha.le hab hj.le) (hl j hj)
    · subst j
      rw [mul_comm (b^r)]
    exact mul_le_mul_of_nonpos_left
      (by simpa only [mul_comm] using scale ha.le hab hj.le) (hr j hj)
  exact nonneg_of_mul_nonneg_left ((mul_nonneg hb (pow_nonneg ha.le r)).trans hcomp)
    (pow_pos (ha.trans_le hab) r)

def test (label : Survival.Config n → ι) (k : ℕ) (p : ℝ → ℝ)
    (v : ℝ → ℕ → ι → ℝ) (y : ℝ) : ℝ :=
  (2 * (count n+y)^2)^k * (∑ x, v y k (label x)) - (count n * p y)^k

structure Inputs (label : Survival.Config n → ι) (Z V : Matrix ι ι ℝ)
    (k : ℕ) (p : ℝ → ℝ) (v : ℝ → ℕ → ι → ℝ) : Prop where
  rows : Rows label Z V
  positive : ∀ y : ℝ, 0 < y → 0 < p y
  solves : ∀ y : ℝ, 0 < y → Column Z V k y (p y) (v y)

theorem test_iff {p : ℝ → ℝ} {v : ℝ → ℕ → ι → ℝ}
    (h : Inputs label Z V k p v) (ha : a ∈ Ioo (0:ℝ) (1/2)) :
    0 ≤ test label k p v (arg n a) ↔ 1 ≤ score n k a := by
  have hy : 0 < arg n a := mul_pos (count_pos n) (Survival.parameter_pos ha)
  have he : (2 * a^2) * (2 * (count n + arg n a)^2) = count n^2 := by
    have h1 := ha.1
    rw [arg,Survival.parameter]
    field_simp
    ring
  have hp := count_pos n
  have h1 := ha.1
  rw [column_pass h.rows ha (h.positive _ hy) (h.solves _ hy),test,sub_nonneg]
  rw [← mul_le_mul_iff_right₀ (pow_pos (show 0 < 2*a^2 by positivity) k),
    ← mul_pow,← mul_assoc ((2*a^2)^k),← mul_pow,he]
  conv_rhs => rw [← mul_le_mul_iff_right₀ (pow_pos hp k)]
  simp only [mul_pow,← pow_mul]
  ring_nf

end
end Theory.KitaevPauli.Ring.GreenPower
