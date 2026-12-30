import RenewalForms

/-!
# A Schur test for length blocks

The hypotheses bound finite row and column sums. This permits
finite Cauchy–Schwarz followed by the limit in the input lengths.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
open Finset Filter Topology
noncomputable section

abbrev Table := ℕ → ℕ → ℝ

structure Sums (d : ℝ) (k : Table) : Prop where
  nn : ∀ m n, 0 ≤ k m n
  row : ∀ m (S : Finset ℕ), ∑ n ∈ S, k m n ≤ d
  col : ∀ n (S : Finset ℕ), ∑ m ∈ S, k m n ≤ d

variable {k l : Table} {d c b r : ℝ} {u v : Series}

theorem Sums.nonneg (h : Sums d k) : 0 ≤ d := by simpa using h.row 0 ∅

theorem Sums.le (h : Sums d k) (hn : ∀ m n, 0 ≤ l m n)
    (hb : ∀ m n, l m n ≤ k m n) : Sums d l where
  nn := hn
  row m S := (sum_le_sum fun n _ => hb m n).trans (h.row m S)
  col n S := (sum_le_sum fun m _ => hb m n).trans (h.col n S)

theorem Sums.scale (h : Sums d k) (hc : 0 ≤ c) :
    Sums (c*d) (fun m n => c*k m n) where
  nn m n := mul_nonneg hc (h.nn m n)
  row m S := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h.row m S) hc
  col n S := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h.col n S) hc

theorem Sums.dot (h : Sums d k) {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n)
    (hb : ∀ n, x n ≤ b) (m : ℕ) : Summable fun n => k m n * x n := by
  refine summable_of_sum_le (fun i => mul_nonneg (h.nn m i) (hx i)) (c := d*b) ?_
  intro S
  have h0 : 0 ≤ b := (hx 0).trans (hb 0)
  calc
    _ ≤ ∑ n ∈ S, k m n * b := sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (hb n) (h.nn m n)
    _ ≤ d*b := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h.row m S) h0

theorem Sums.square (h : Sums d k) (x : ℕ → ℝ) (m : ℕ) (S : Finset ℕ) :
    (∑ n ∈ S, k m n * x n)^2 ≤ d * ∑ n ∈ S, k m n * x n ^ 2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq S (fun n => Real.sqrt (k m n))
    (fun n => Real.sqrt (k m n) * x n)
  simp only [← mul_assoc, ← pow_two, mul_pow, Real.sq_sqrt (h.nn m _)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (h.row m S)
    (sum_nonneg fun n _ => mul_nonneg (h.nn m n) (sq_nonneg _)))

theorem Sums.rectangle (h : Sums d k) (x : ℕ → ℝ) (T S : Finset ℕ)
    (hx : ∑ n ∈ S, x n^2 ≤ b^2) :
    ∑ m ∈ T, (∑ n ∈ S, k m n * x n)^2 ≤ (d*b)^2 := by
  apply le_trans (sum_le_sum fun m _ => h.square x m S)
  rw [← Finset.mul_sum, Finset.sum_comm, mul_pow, pow_two d, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx h.nonneg)
  rw [Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h.col n T) (sq_nonneg _)

def levelNorm (r : ℝ) (u : Series) (n : ℕ) := r^n * size n u

theorem level_nonneg (hr : 0 ≤ r) (u : Series) (n : ℕ) :
    0 ≤ levelNorm r u n := mul_nonneg (pow_nonneg hr _) (size_nonneg _ _)

theorem Sums.schur (h : Sums d k) (hr : 0 ≤ r) (hu : AtMost r b u)
    (hv : ∀ m, levelNorm r v m ≤ ∑' n, k m n * levelNorm r u n) :
    AtMost r (d*b) v := by
  let x := levelNorm r u
  have ht (m : ℕ) := h.dot (level_nonneg hr u) hu.within m
  refine ⟨mul_nonneg h.nonneg hu.nonneg, fun T => ?_⟩
  apply le_trans (sum_le_sum fun m _ =>
    pow_le_pow_left₀ (level_nonneg hr v m) (hv m) 2)
  have he := tendsto_finsetSum T fun m _ => ((ht m).hasSum.pow 2)
  exact le_of_tendsto he (Eventually.of_forall fun S => h.rectangle x T S (hu.bound S))

end
end Theory.KitaevCut.Renewal.Galerkin
