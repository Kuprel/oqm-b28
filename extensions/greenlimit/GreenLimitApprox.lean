import GreenLimitSize

/-!
# The trial vector distinguishes the two resolvents
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenLimit
open KitaevCut UnsolvedTargets ConeLimit Single
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {u v w : Green.Vec n} {P G H : Green.Mat n}

open ConeWeights

theorem response_error (ha : a = 9/20 ∨ a = 5/11) (hn : 10^130 ≤ n+3)
    (hw : Green.op a n *ᵥ w = ((n+3:ℕ):ℝ) • product n)
    (hb : b = 5/11 ∨ b = 1/2) :
    |w ⬝ᵥ (Green.op b n *ᵥ product n) -
      (2/b^2 * mean b) * ((n+3:ℕ):ℝ) * (w ⬝ᵥ product n)| ≤
      ((n+3:ℕ):ℝ) * (product n ⬝ᵥ product n) / 100000 := by
  have e := product_pairing hb _ (response_size ha hn hw)
  rw [product_sq,← product_signed,star_smul,smul_dotProduct,smul_dotProduct] at e
  simp only [star_ofNat,smul_eq_mul,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero,metric] at e
  rw [metric_op,abs_le]
  rw [abs_le] at e
  have p := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n+3)) (product_pos n).le
  rcases hb with rfl|rfl <;> constructor <;> linarith only [e.1,e.2,p]

theorem self_pair
    (hw : Green.op a n *ᵥ w = ((n+3:ℕ):ℝ) • product n) :
    w ⬝ᵥ (Green.op a n *ᵥ product n) =
      ((n+3:ℕ):ℝ) * (product n ⬝ᵥ product n) := by
  rw [paired (op_symm _ _),hw,smul_dotProduct,smul_eq_mul]

theorem affine_pair (hw : Green.Supported w) :
    w ⬝ᵥ (Green.op (1/2) n *ᵥ product n) =
      10 * (w ⬝ᵥ (Green.op (5/11) n *ᵥ product n)) -
      9 * (w ⬝ᵥ (Green.op (9/20) n *ᵥ product n)) +
      2/45 * ((n+3:ℕ):ℝ) * (w ⬝ᵥ product n) := by
  simp only [dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : negative x
  · rw [interpolate _ hx]
    ring
  simp only [hw _ hx,zero_mul,mul_zero,sub_zero,add_zero]

end
end Theory.KitaevPauli.Ring.GreenLimit
