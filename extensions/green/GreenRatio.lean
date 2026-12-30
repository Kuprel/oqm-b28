import GreenPolynomial

/-!
# Comparing ratios of polynomial coefficients

The denominator has a double zero at the origin. Its other coefficients
are positive. Adjacent comparisons imply the two-point inequality on
the entire positive real axis, even with those initial zeros.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli.Ring.Green
open Matrix ManyBitPauli KitaevLimit Set
open scoped Fin.CommRing
noncomputable section

def poly (d : ℕ) (a : ℕ → ℝ) (x : ℝ) := ∑ i ∈ Finset.range (d+1), a i * x^i

structure Den (d : ℕ) (b : ℕ → ℝ) : Prop where
  large : 2 ≤ d
  zero : b 0 = 0
  one : b 1 = 0
  pos : ∀ i, 2 ≤ i → i ≤ d → 0 < b i

structure Ratio (d : ℕ) (a b : ℕ → ℝ) : Prop where
  den : Den d b
  num : ∀ i, i ≤ d → 0 ≤ a i
  adj : ∀ i, i < d → a (i+1) * b i ≤ a i * b (i+1)

variable {d : ℕ} {a b : ℕ → ℝ} {x y : ℝ}

theorem Den.nonneg (h : Den d b) (i : ℕ) (hi : i ≤ d) : 0 ≤ b i := by
  rcases i with _|_|i
  · exact h.zero.ge
  · exact h.one.ge
  · exact (h.pos _ (by omega) hi).le

theorem Den.value (h : Den d b) (hx : 0 < x) : 0 < poly d b x := by
  apply Finset.sum_pos'
  · exact fun i hi => mul_nonneg (h.nonneg i (by simp at hi; omega)) (pow_nonneg hx.le _)
  · exact ⟨2, Finset.mem_range.mpr (Nat.lt_succ_of_le h.large),
      mul_pos (h.pos _ le_rfl h.large) (pow_pos hx _)⟩

theorem Ratio.cross (h : Ratio d a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ d) :
    a j * b i ≤ a i * b j := by
  by_cases hi : i < 2
  · have hv : b i = 0 := by
      interval_cases i
      · exact h.den.zero
      · exact h.den.one
    rw [hv,mul_zero]
    exact mul_nonneg (h.num _ (by omega)) (h.den.nonneg _ hj)
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    apply le_of_mul_le_mul_right _ (h.den.pos j (by omega) (by omega))
    have h₁ := mul_le_mul_of_nonneg_right (h.adj j (by omega)) (h.den.nonneg i (by omega))
    have h₂ := mul_le_mul_of_nonneg_right (ih (by omega)) (h.den.nonneg (j+1) hj)
    linarith only [h₁,h₂]

theorem power_pair (hx : 0 ≤ x) (hxy : x ≤ y) {i j : ℕ} (hij : i ≤ j) :
    y^i * x^j ≤ x^i * y^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add, pow_add]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy k)
    (mul_nonneg (pow_nonneg hx i) (pow_nonneg (hx.trans hxy) i))
  linarith only [h]

theorem Ratio.pair (h : Ratio d a b) (hx : 0 ≤ x) (hxy : x ≤ y)
    (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) :
    0 ≤ (a i * b j - a j * b i) * (x^i*y^j - y^i*x^j) := by
  rcases le_total i j with h'|h'
  · exact mul_nonneg (sub_nonneg.mpr (h.cross h' hj)) (sub_nonneg.mpr (power_pair hx hxy h'))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h.cross h' hi))
      (sub_nonpos.mpr (by simpa only [mul_comm] using power_pair hx hxy h'))

theorem Ratio.order (h : Ratio d a b) (hx : 0 < x) (hxy : x ≤ y) :
    poly d a y / poly d b y ≤ poly d a x / poly d b x := by
  rw [div_le_div_iff₀ (h.den.value (hx.trans_le hxy)) (h.den.value hx)]
  let R := Finset.range (d+1)
  have hp : 0 ≤ ∑ i ∈ R, ∑ j ∈ R, (a i * b j - a j * b i) * (x^i*y^j - y^i*x^j) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      h.pair hx.le hxy i j (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hv : ∀ i j, (a i * b j - a j * b i) * (x^i*y^j - y^i*x^j) =
      (a i*x^i)*(b j*y^j) - (a i*y^i)*(b j*x^j) -
      (b i*x^i)*(a j*y^j) + (b i*y^i)*(a j*x^j) := by intros; ring
  simp only [hv,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul] at hp
  unfold poly
  unfold R at hp
  linarith

end
end Theory.KitaevPauli.Ring.Green
