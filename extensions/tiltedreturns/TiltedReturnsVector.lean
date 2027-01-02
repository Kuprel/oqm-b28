import TiltedReturnsDiscount

/-! Finite sums of successive images under a nonnegative matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.TiltedReturns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

def block (A : Table n) (k : ℕ) (x : Config n → ℝ) :=
  ∑ j ∈ Finset.range k, A^j *ᵥ x

theorem block_zero (A : Table n) (x : Config n → ℝ) : block A 0 x = 0 := by simp [block]

theorem block_step (A : Table n) (x : Config n → ℝ) (k : ℕ) :
    block A (k+1) x = x + A *ᵥ block A k x := by
  unfold block
  rw [Finset.sum_range_succ',mulVec_sum]
  simp only [pow_zero,one_mulVec,mulVec_mulVec,pow_succ' A,add_comm]

theorem block_pos (ha : Positive A) (hx : 0 ≤ x) (k : ℕ) : 0 ≤ block A k x := by
  unfold block
  exact Finset.sum_nonneg fun j _ => positive_vec (positive_pow ha j) hx

theorem block_mono (ha : Positive A) (hx : 0 ≤ x) (k : ℕ) :
    block A k x ≤ block A (k+1) x := by
  rw [block,block,Finset.sum_range_succ]
  exact le_add_of_nonneg_right (positive_vec (positive_pow ha k) hx)

theorem block_vec (ha : Positive A) (h : x ≤ y) (k : ℕ) :
    block A k x ≤ block A k y := by
  unfold block
  exact Finset.sum_le_sum fun j _ => order_vec (positive_pow ha j) h

theorem block_adj (A : Table n) (x y : Config n → ℝ) (k : ℕ) :
    x ⬝ᵥ block A k y = block Aᵀ k x ⬝ᵥ y := by
  rw [block,block,dotProduct_sum,sum_dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_mulVec,← mulVec_transpose,transpose_pow]

theorem scale_pos (hr : 0 ≤ r) (ha : Positive A) : Positive (r • A) := by
  intro u v
  exact mul_nonneg hr (ha u v)

theorem scale_vec (h : 0 ≤ x) (hr : r ≤ 1) : r • x ≤ x := by
  intro u
  exact mul_le_of_le_one_left (h u) hr

theorem block_scale (ha : Positive A) (hx : 0 ≤ x) (hr : 0 ≤ r) (hh : r ≤ 1) (k : ℕ) :
    block (r • A) k x ≤ block A k x := by
  unfold block
  refine Finset.sum_le_sum fun j _ => ?_
  rw [_root_.smul_pow,smul_mulVec]
  exact scale_vec (positive_vec (positive_pow ha j) hx) (pow_le_one₀ hr hh)

theorem block_form (hk : 0 < k) (ha : Positive A) (hx : 0 ≤ x)
    (hf : ∀ y, y ⬝ᵥ A *ᵥ y ≤ (1-1/(4*(k:ℝ))) * (y ⬝ᵥ y)) :
    block A k x ⬝ᵥ block A k x ≤ 4*k*(block A k x ⬝ᵥ x) := by
  let w := block A k x
  have hh : w ≤ x + A *ᵥ w := by
    rw [show w = block A k x from rfl,← block_step]
    exact block_mono ha hx k
  have hp := dotProduct_le_dotProduct_of_nonneg_left hh (block_pos ha hx k)
  change w ⬝ᵥ w ≤ w ⬝ᵥ (x + A *ᵥ w) at hp
  rw [dotProduct_add] at hp
  change w ⬝ᵥ w ≤ 4*k*(w ⬝ᵥ x)
  have h0 : (w ⬝ᵥ w)/(4*k) ≤ w ⬝ᵥ x := by
    rw [div_eq_mul_one_div]
    linarith only [hp,hf w]
  rw [div_le_iff₀ (by positivity)] at h0
  linarith only [h0]

end
end Theory.KitaevPauli.Ring.TiltedReturns
