import BoundaryPair

/-!
# Summing first-bond measurements

The quadratic trial inequalities are sufficient for a two-sided
quadrature bound. No derivative or spectral gap estimate is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Boundary
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

open Finset

def point (a : ℝ) (m j : ℕ) := (j:ℝ)*(a/m)

def row (t a : ℝ) (m n : ℕ) :=
  2*(a/m)*∑ j ∈ range m, deficit t (point a m (j+1)) n

theorem point_zero (a : ℝ) (m : ℕ) : point a m 0 = 0 := by simp [point]

theorem point_end (hm : 0 < m) (a : ℝ) : point a m m = a := by
  unfold point
  field_simp

theorem point_diff (a : ℝ) (m j : ℕ) :
    point a m (j+1) - point a m j = a/m := by
  unfold point
  rw [Nat.cast_add,Nat.cast_one]
  ring

theorem point_nonneg (ha : 0 ≤ a) (m j : ℕ) : 0 ≤ point a m j := by
  unfold point
  positivity

theorem right_points (ht : 0 < t) (ha : 0 ≤ a) (m n : ℕ) :
    (∑ j ∈ range m, deficit t (point a m j) n) ≤
      ∑ j ∈ range m, deficit t (point a m (j+1)) n := by
  have h := sum_range_succ' (fun j => deficit t (point a m j) n) m
  rw [sum_range_succ,point_zero] at h
  linarith only [h,(deficit_bounds ht le_rfl n).2,
    (deficit_bounds ht (point_nonneg ha m m) n).1]

theorem row_error (ht : 0 < t) (ha : 0 ≤ a) (hm : 0 < m) (n : ℕ) :
    |row t a m n - (inserted t a n - total t n)| ≤ a^2/m := by
  let f := fun j => inserted t (point a m j) n
  let g := fun j => deficit t (point a m j) n
  have e : ∑ j ∈ range m, (f (j+1) - f j) = inserted t a n - total t n := by
    rw [sum_range_sub]
    unfold f
    rw [point_end hm,point_zero,inserted_zero ht]
  have he : (m:ℝ)*(a/m)^2 = a^2/m := by field_simp
  have hi : ∀ j, f (j+1) - f j ≤ 2*(a/m)*g j + (a/m)^2 := by
    intro j
    have h := trial ht (point_nonneg ha m j) (point_nonneg ha m (j+1)) n
    rw [point_diff] at h
    unfold f g
    linarith only [h]
  have lo : ∀ j, 2*(a/m)*g (j+1) ≤ (f (j+1) - f j) + (a/m)^2 := by
    intro j
    have h := trial ht (point_nonneg ha m (j+1)) (point_nonneg ha m j) n
    rw [← neg_sub (point a m (j+1)),point_diff] at h
    unfold f g
    linarith only [h]
  have h₁ := sum_le_sum (s := range m) fun j _ => hi j
  have h₂ := sum_le_sum (s := range m) fun j _ => lo j
  simp only [sum_add_distrib,← Finset.mul_sum,e,sum_const,card_range,nsmul_eq_mul,he] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left (right_points ht ha m n)
    (by positivity : 0 ≤ 2*(a/m))
  unfold g at h₁ h₂
  unfold row
  exact abs_le.mpr ⟨by linarith only [h₁,h₃],by linarith only [h₂]⟩


def grid (t a : ℝ) (m n : ℕ) := ∑ i ∈ range m, row t a m (n+i)

theorem row_nonneg (ht : 0 < t) (ha : 0 ≤ a) (m n : ℕ) : 0 ≤ row t a m n :=
  mul_nonneg (by positivity) (sum_nonneg fun j _ =>
    (deficit_bounds ht (point_nonneg ha m (j+1)) n).1)

theorem grid_nonneg (ht : 0 < t) (ha : 0 ≤ a) (m n : ℕ) : 0 ≤ grid t a m n :=
  sum_nonneg fun _ _ => row_nonneg ht ha _ _

theorem upper_grid (ht : 0 < t) (ha : 0 ≤ a) (hat : a ≤ t) (hm : 0 < m) (n : ℕ) :
    grid t a m n ≤ m*limit t + error t + a^2 := by
  let f := fun i => total t (n+i)
  have h := sum_le_sum (s := range m) fun i _ =>
    show row t a m (n+i) ≤ (f (i+1)-f i) + a^2/m by
      have e := inserted_mono ht ha hat (n+i)
      rw [inserted_end ht] at e
      unfold f
      rw [← Nat.add_assoc]
      linarith only [e,(abs_le.mp (row_error ht ha hm (n+i))).2]
  rw [sum_add_distrib,sum_range_sub,sum_const,card_range,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at h
  change grid t a m n ≤ _
  have he := (abs_le.mp (block_error ht n m)).2
  unfold f at h
  rw [Nat.add_zero] at h
  exact h.trans (by linarith only [he])

theorem lower_grid (ht : 0 < t) (hm : 0 < m) (n : ℕ) :
    m*limit t - error t - t^2 ≤ grid t t m n := by
  let f := fun i => total t (n+i)
  have h := sum_le_sum (s := range m) fun i _ =>
    show f (i+1)-f i ≤ row t t m (n+i) + t^2/m by
      have e := (abs_le.mp (row_error ht ht.le hm (n+i))).1
      rw [inserted_end ht] at e
      unfold f
      rw [← Nat.add_assoc]
      linarith only [e]
  rw [sum_add_distrib,sum_range_sub,sum_const,card_range,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at h
  unfold f at h
  rw [Nat.add_zero] at h
  unfold grid
  linarith only [h,(abs_le.mp (block_error ht n m)).1]

theorem grid_error (ht : 0 < t) (hm : 0 < m) (n : ℕ) :
    |grid t t m n / m - limit t| ≤ (error t + t^2)/m := by
  have hp : 0 < (m:ℝ) := by positivity
  rw [abs_le]
  constructor <;> field_simp <;>
    linarith only [upper_grid ht ht.le le_rfl hm n,lower_grid ht hm n]

end
end Theory.KitaevCut.Boundary
