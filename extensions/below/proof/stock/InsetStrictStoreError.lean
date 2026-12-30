import InsetStrictStoreSplit

/-!
# Rounding errors for the two bilinear evaluations
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Finset Guard Matrix
noncomputable section

variable {I : Type} [Fintype I]

theorem approx_bound {x a ε : ℝ} (ha : |a| ≤ 128) (he : ε ≤ 1) (h : |x-a| ≤ ε) :
    |x| ≤ 256 := by
  have hr := abs_add_le (x-a) a
  rw [sub_add_cancel] at hr
  linarith

theorem pair_abs {x y a b ε : ℝ} (ha : |a| ≤ 128) (hb : |b| ≤ 128)
    (he : ε ≤ 1) (hx : |x-a| ≤ ε) (hy : |y-b| ≤ ε) :
    |x*y-a*b| ≤ 384*ε := by
  have hh := approx_bound ha he hx
  rw [show x*y-a*b = x*(y-b) + (x-a)*b by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hp := (abs_nonneg _).trans hx
  exact (add_le_add (mul_le_mul hh hy (abs_nonneg _) (by norm_num))
    (mul_le_mul hx hb (abs_nonneg _) hp)).trans (by linarith)

theorem sum_control {ε : ℝ} {f : I → ℝ} (hn : Fintype.card I ≤ 2^13)
    (h : ∀ i, |f i| ≤ ε) (he : 0 ≤ ε) : |∑ i, f i| ≤ 2^13 * ε := by
  calc
    _ ≤ ∑ i, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, ε := sum_le_sum (fun i _ => h i)
    _ = (Fintype.card I:ℝ) * ε := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) he

theorem value_control {ε : ℝ} {A : Matrix I I ℝ} {x y a b : I → ℝ}
    (hn : Fintype.card I ≤ 2^13) (hA : ∀ i j, |A i j| ≤ 8192)
    (ha : ∀ i, |a i| ≤ 128) (hb : ∀ i, |b i| ≤ 128)
    (he : ε ≤ 1) (hp : 0 ≤ ε) (hx : ∀ i, |x i-a i| ≤ ε) (hy : ∀ i, |y i-b i| ≤ ε) :
    |Defect.value A x y - Defect.value A a b| ≤ 2^13*(2^13*(8192*(384*ε))) := by
  rw [Defect.value,Defect.value,← sum_sub_distrib]
  apply sum_control hn _ (by positivity)
  intro i
  rw [← sum_sub_distrib]
  apply sum_control hn _ (by positivity)
  intro j
  rw [show x i * A i j * y j - a i * A i j * b j =
    A i j * (x i * y j - a i * b j) by ring,abs_mul]
  exact mul_le_mul (hA i j) (pair_abs (ha i) (hb j) he (hx i) (hy j)) (abs_nonneg _) (by norm_num)

theorem shift_error : |(1e-26:ℝ) - (shift:ℝ)/2^480| ≤ 1/2^480 := by
  have hi : shift = 31217485503159922313815972297931663057485981426649711508591569596253717388197656201203061030634919711598269311214066228 := by decide
  rw [hi]
  norm_num

variable {d : Source} {n : ℕ} {c : Table} {X : Rows}

theorem Valid.last (h : Valid d n c) (i : Idx n) : |endAt d i| ≤ 128 :=
  real_abs (h.ends i.isLt).2.1

theorem Valid.head (h : Valid d n c) (i : Idx n) : |beginAt d i| ≤ 128 :=
  real_abs (h.ends i.isLt).1

theorem Valid.move (h : Valid d n c) (b : Bool) (i j : Idx n) : |letter d b i j| ≤ 128 := by
  rw [letter]
  split
  · exact real_abs (h.limited i.isLt j j.isLt)
  · norm_num

theorem RowsValid.headCost (h : RowsValid d n c X) (he : energyTest d n X = true)
    {u : Idx n → ℝ} (hu : ∀ i, |u i - beginAt d i| ≤ 1/2^154) :
    Defect.value (StrictStorage.gram n X) u u ≤ (5.938e-9:ℝ)^2 := by
  have hh := value_control (I := Idx n) (by simpa [Idx] using h.dim)
    h.gram h.head h.head (by norm_num) (by positivity) hu hu
  have hc : Defect.value (StrictStorage.gram n X) (beginAt d) (beginAt d) ≤ (5.937e-9:ℝ)^2 := by
    rw [← cost_real]
    have hx : (StrictStorage.cost d n X:ℝ)*10^26 ≤ 59370^2 * 2^480 := by exact_mod_cast h.cost he
    linarith only [hx]
  linarith only [hc,(abs_le.mp hh).2]

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
