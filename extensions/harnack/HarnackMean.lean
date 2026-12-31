import PropagationLayer

/-!
# Geometric means of positive supersolutions

Only the off-diagonal entries of the generator need to be nonnegative.
The two extra nonnegative matrices may have overlapping supports.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {A B E F G : Mat n} {u v f : Cube n → ℝ}

def Entries (A : Mat n) : Prop := ∀ i j, 0 ≤ A i j

def Minor (A E : Mat n) (t : ℝ) : Prop := ∀ i j, i ≠ j → t * E i j ≤ A i j

def Above (A : Mat n) (u : Cube n → ℝ) (r : ℝ) : Prop :=
  ∀ i, (A *ᵥ u) i ≤ r * u i

def mean (u v : Cube n → ℝ) : Cube n → ℝ := fun i => √(u i * v i)

def tilt (t c : ℝ) := 2*c+c^2/t

theorem tilt_ge (ht : 0 < t) (c : ℝ) : 2*c ≤ tilt t c :=
  le_add_of_nonneg_right (div_nonneg (sq_nonneg c) ht.le)

theorem tilt_pos (ht : 0 < t) (hc : 0 < c) : 0 < tilt t c :=
  (show 0 < 2*c by positivity).trans_le (tilt_ge ht c)

theorem square_mix (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : t*(x+y) ≤ a) (c : ℝ) :
    (a+c*(x+y))^2 ≤ (a+tilt t c*x)*(a+tilt t c*y) := by
  have h : c^2 * (x+y)^2 ≤ (tilt t c-2*c) * a * (x+y) := by
    rw [tilt,add_sub_cancel_left]
    calc
      _ = c^2/t * (t*(x+y)) * (x+y) := by field_simp
      _ ≤ _ := by gcongr
  linarith only [h,mul_nonneg (sq_nonneg (tilt t c)) (mul_nonneg hx hy)]

theorem twice_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z^2 ≤ x*y) :
    2*z ≤ x+y := by
  by_contra! h
  have e := mul_pos (show 0 < 2*z-(x+y) by linarith) (show 0 < 2*z+(x+y) by linarith)
  nlinarith only [e,hz,sq_nonneg (x-y)]

theorem off_row (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c^2 ≤ a*b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 ≤ k) (hh : 0 ≤ h) :
    2 * (c * √(x*y)) * √(k*h) ≤ a*x*h + b*y*k := by
  rw [mul_assoc 2]
  refine twice_le (by positivity) (by positivity) ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ x*y*(k*h) by positivity)]

theorem mean_pos (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    ∀ i, 0 < mean u v i := fun i => Real.sqrt_pos.mpr (mul_pos (hu i) (hv i))

theorem mean_sq (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i : Cube n) :
    mean u v i ^ 2 = u i * v i := Real.sq_sqrt (mul_pos (hu i) (hv i)).le

theorem row_mix (ht : 0 < t) (hc : 0 < c) (hE : Entries E) (hF : Entries F)
    (hA : Minor A (E+F) t) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i j : Cube n) :
    2 * ((A+c • (E+F)) i j * mean u v j) * mean u v i ≤
      (A+tilt t c • E) i j * u j * v i + (A+tilt t c • F) i j * v j * u i := by
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases he : i = j
  · subst j
    have h := mul_le_mul_of_nonneg_right (tilt_ge ht c)
      (mul_nonneg (add_nonneg (hE i i) (hF i i)) (mul_pos (hu i) (hv i)).le)
    nlinarith only [h,congrArg (fun a => (2*(A i i+c*(E i i+F i i)))*a) (mean_sq hu hv i)]
  · have l : t * (E i j + F i j) ≤ A i j := hA i j he
    have m := tilt_pos ht hc
    have h := (mul_nonneg ht.le (add_nonneg (hE i j) (hF i j))).trans l
    exact off_row (add_nonneg h (mul_nonneg m.le (hE i j)))
      (add_nonneg h (mul_nonneg m.le (hF i j))) (square_mix ht (hE i j) (hF i j) l c)
      (hu j).le (hv j).le (hu i).le (hv i).le

theorem above_mix (ht : 0 < t) (hc : 0 < c) (hE : Entries E) (hF : Entries F)
    (hA : Minor A (E+F) t) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hp : Above (A+tilt t c • E) u a) (hq : Above (A+tilt t c • F) v b) :
    Above (A+c • (E+F)) (mean u v) ((a+b)/2) := by
  intro i
  have l : 2*((A+c • (E+F)) *ᵥ mean u v) i * mean u v i ≤
      ((A+tilt t c • E) *ᵥ u) i * v i + ((A+tilt t c • F) *ᵥ v) i * u i := by
    simp only [mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => row_mix ht hc hE hF hA hu hv i j
  apply le_of_mul_le_mul_right _ (mean_pos hu hv i)
  linarith only [l,mul_le_mul_of_nonneg_right (hp i) (hv i).le,
    mul_le_mul_of_nonneg_right (hq i) (hu i).le,
    congrArg (fun y => (a+b)*y) (mean_sq hu hv i)]

end
end Theory.KitaevCut.Harnack
