import GreenLimitTrial
import ConeLimitBound

/-!
# Transferring the inner product and energy estimates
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

theorem metric (u v : Green.Vec n) :
    (star (signedLift u) ⬝ᵥ signedLift v).re = u ⬝ᵥ v := by
  rw [dotProduct,dotProduct,Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.star_apply,signedLift,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  linear_combination (u x * v x) * gauge_sq x

theorem metric_sq (v : Green.Vec n) : nsq (signedLift v) = v ⬝ᵥ v := by
  rw [← metric,nsq_star,Complex.ofReal_re]

theorem metric_nonneg (v : Green.Vec n) : 0 ≤ v ⬝ᵥ v := by
  rw [← metric_sq]
  exact InverseCone.size_nonneg _

theorem product_sq (n : ℕ) :
    nsq (trial (n+3)) = product n ⬝ᵥ product n := by
  rw [← product_signed,metric_sq]

theorem product_pos (n : ℕ) : 0 < product n ⬝ᵥ product n := by
  rw [← product_sq]
  exact trial_pos _

theorem metric_op (a : ℝ) (u v : Green.Vec n) :
    u ⬝ᵥ (Green.op a n *ᵥ v) =
      2/a^2 * (star (signedLift u) ⬝ᵥ hamiltonian (n+3) a *ᵥ signedLift v).re := by
  rw [dotProduct,dotProduct,Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [real_row]
  simp only [Pi.star_apply,signedLift,Complex.star_def,Complex.conj_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem energy_metric (ha : a ≠ 0) (w : Green.Vec n) :
    2 * ringE a n * (w ⬝ᵥ w) ≤ a^2 * (w ⬝ᵥ Green.op a n *ᵥ w) := by
  have h := InverseCone.energy_bound a (signedLift w)
  rw [metric_sq] at h
  refine h.trans_eq ?_
  rw [metric_op,hamiltonian,pow_two (charge (n+3) a),smul_mulVec,dotProduct_smul,
    nsq_mulVec (charge_herm (by omega) _)]
  simp
  field_simp

end
end Theory.KitaevPauli.Ring.GreenLimit
