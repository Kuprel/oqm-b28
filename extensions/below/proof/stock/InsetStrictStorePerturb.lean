import InsetStrictStoreFloors

/-!
# Propagation of the errors of the two zero runs
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
noncomputable section

structure Close {n : ℕ} (x y : Values n) : Prop where
  a : ∀ i, |x.a i - y.a i| ≤ 1/2^232
  b : ∀ i, x.b i = y.b i
  p : ∀ i, |x.p i - y.p i| ≤ 1/2^180
  q : ∀ i, |x.q i - y.q i| ≤ 1/2^180
  u : ∀ i, x.u i = y.u i
  v : ∀ i, |x.v i - y.v i| ≤ 1/2^156
  w : ∀ i, |x.w i - y.w i| ≤ 1/2^156
  T : ∀ b i j, x.T b i j = y.T b i j
  head : ∀ i, |x.a i| ≤ 2
  endVec : ∀ i, |x.b i| ≤ 1
  control : ∀ i, |y.q i| ≤ 64

variable {n : ℕ} {x y : Values n}

theorem Close.front (h : Close x y) (i : Site n) :
    |firstValue x eps i - firstValue y eps i| ≤ 1/2^155 := by
  cases i <;> simp only [firstValue]
  · exact (h.a _).trans (by norm_num)
  · rw [← _root_.mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.a _) (abs_nonneg _)).trans (by norm_num [eps])
  · exact (h.a _).trans (by norm_num)
  · norm_num
  · norm_num
  · rw [← _root_.mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.w _) (abs_nonneg _)).trans (by norm_num [eps])

theorem Close.last (h : Close x y) (i : Site n) :
    |finalValue x eps i - finalValue y eps i| ≤ 1/2^155 := by
  cases i <;> simp [finalValue,h.u,h.b]
  rename_i i
  have h₁ := abs_le.mp (h.v i)
  unfold eps
  rw [abs_le]
  constructor <;> linarith

theorem Close.mixed (h : Close x y) (i j : Fin n) :
    |1.0125*(eps*(x.b i*x.p j-x.q i*x.a j)) - 1.0125*(eps*(y.b i*y.p j-y.q i*y.a j))|
      ≤ 1/2^160 := by
  have h₀ : |x.b i * (x.p j - y.p j)| ≤ 1 * (1/2^180) := by
    rw [abs_mul]
    exact mul_le_mul (h.endVec i) (h.p j) (abs_nonneg _) (by norm_num)
  have h₁ : |(x.q i - y.q i) * x.a j| ≤ 1/2^180 * 2 := by
    rw [abs_mul]
    exact mul_le_mul (h.q i) (h.head j) (abs_nonneg _) (by positivity)
  have h₂ : |y.q i * (x.a j - y.a j)| ≤ 64 * (1/2^232) := by
    rw [abs_mul]
    exact mul_le_mul (h.control i) (h.a j) (abs_nonneg _) (by norm_num)
  rw [← h.b,abs_le]
  unfold eps
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂]

theorem Close.delay (h : Close x y) (j : Fin n) :
    |1.0125*(-2*x.a j) - 1.0125*(-2*y.a j)| ≤ 1/2^160 := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h.a j)]

theorem Close.step (h : Close x y) (t : Bool) (i j : Site n) :
    |1.0125*edge x eps t i j - 1.0125*edge y eps t i j| ≤ 1/2^160 := by
  cases t <;> cases i <;> cases j <;>
    simp only [edge,h.T,h.b,h.u,sub_self,abs_zero,show (0:ℝ) ≤ 1/2^160 by positivity]
  · exact h.delay _
  · rename_i i j
    have ht := h.mixed i j
    rw [h.b] at ht
    exact ht
  · exact h.delay _

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
