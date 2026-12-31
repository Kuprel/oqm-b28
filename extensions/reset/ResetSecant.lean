import ResetState

/-!
# Exact two-coupling identity for the excess overlap
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

def ordinary (u v : Vec n) := (u ⬝ᵥ (kernel 0 n *ᵥ v)) / (size n * (u ⬝ᵥ v))

def excess (u v : Vec n) := pair u v - mean u * mean v

theorem ordinary_comm (u v : Vec n) : ordinary u v = ordinary v u := by
  rw [ordinary,ordinary,dot_symm (kernel_symm _ _),dotProduct_comm u v]

theorem row_relation (ha : α ∈ Ioo (0:ℝ) (1/2)) {u v : Vec n} (hu : Mode α u)
    (hv : ∀ x, 0 < v x) :
    parameter α * (pair v u - value α n) = (1 + parameter α)*(1 - ordinary v u) := by
  have h := congrArg (fun x => v ⬝ᵥ x) hu.2
  simp only [split_walk (parameter α) u,dotProduct_add,dotProduct_smul,smul_eq_mul,
    factor_value ha] at h
  have hn := size_pos n
  have hq := dot_pos hv hu.1
  unfold ordinary pair
  field_simp
  linarith only [h]

theorem gap_relation (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    {u v : Vec n} (hu : Mode α u) (hv : Mode β v) :
    (parameter α - parameter β) * excess u v =
      parameter α * parameter β * (value α n * loss β n - value β n * loss α n) := by
  have hx := row_relation ha hu hv.1
  have hy := row_relation hb hv hu.1
  rw [ordinary_comm v u,pair_comm v u] at hx
  rw [excess,mean_eq ha hu,mean_eq hb hv]
  unfold value at hx hy ⊢
  linear_combination (1 + parameter β) * hx - (1 + parameter α) * hy

theorem strict_param (ha : 0 < α) (hab : α < β) :
    parameter β < parameter α := by
  have hb := ha.trans hab
  rw [parameter,parameter,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

def change (α β : ℝ) (n : ℕ) :=
  (parameter α * parameter β * (value α n * loss β n - value β n * loss α n)) /
    (parameter α - parameter β)

theorem excess_eq (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) {u v : Vec n} (hu : Mode α u) (hv : Mode β v) :
    excess u v = change α β n := by
  have hp := sub_pos.mpr (strict_param ha.1 hab)
  rw [change,eq_div_iff hp.ne',mul_comm]
  exact gap_relation ha hb hu hv

theorem finite_test (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) {u v : Vec n} (hu : Mode α u) (hv : Mode β v) :
    pair u v ≤ mean u * mean v ↔ value α n * loss β n ≤ value β n * loss α n := by
  have hp := sub_pos.mpr (strict_param ha.1 hab)
  have h {x y : ℝ} (hx : 0 < x) : x * y ≤ 0 ↔ y ≤ 0 := by
    rw [← mul_zero x, mul_le_mul_iff_right₀ hx,mul_zero]
  rw [← sub_nonpos,← sub_nonpos (a := value α n * loss β n),← h hp,
    ← excess,gap_relation ha hb hu hv]
  exact h (mul_pos (parameter_pos ha) (parameter_pos hb))

end
end Theory.KitaevPauli.Ring.Reset
