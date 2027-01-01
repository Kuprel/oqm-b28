import GreenRowsLimit
import GreenLimitFinal

/-!
# Lifting solutions of the compressed system to the full ring
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.RowsLimit
open KitaevCut UnsolvedTargets ConeLimit Single GreenLimit GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

def extend (w : Survival.Config n → ℝ) : Green.Vec n :=
  fun x => if hx : negative x then w ⟨x,hx⟩ else 0

theorem extend_ok (w : Survival.Config n → ℝ) : Green.Supported (extend w) :=
  fun _ hx => dite_eq_right hx

theorem extend_at (w : Survival.Config n → ℝ) (x : Survival.Config n) :
    extend w x.1 = w x := dite_eq_left x.2

theorem local_row (ha : 0 < a) (w : Survival.Config n → ℝ)
    (i : Fin (n+3)) (x : Survival.Config n) :
    count n * (2/a^2) * part a i (extend w) x.1 =
      4 * (count n * occ (x.1 i) * (w x - w (Survival.turn i x)) +
        (count n * Survival.parameter a) * (2*occ (x.1 i)*w x - w (Survival.turn i x)) +
        count n * (Survival.parameter a)^2 * w x) := by
  rw [part,extend_at,show pairFlip (i+1) x.1 = (Survival.turn i x).1 from rfl,extend_at]
  unfold z occ Survival.parameter
  split <;> field_simp <;> ring

theorem full_row (ha : 0 < a) (w : Survival.Config n → ℝ)
    (x : Survival.Config n) :
    count n * (Green.op a n *ᵥ extend w) x.1 =
      4 * (op n (Survival.parameter a) *ᵥ w) x := by
  rw [op_eq _ _ x.2,← mul_assoc,Finset.mul_sum]
  simp only [local_row ha,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [op_row,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,count]
  ring

theorem lift_input (ha : 0 < a) {w : Survival.Config n → ℝ}
    (hw : op n (Survival.parameter a) *ᵥ w = fun x => amp x.1) :
    Green.op a n *ᵥ ((count n^2 / 4) • extend w) = ((n+3:ℕ):ℝ) • product n := by
  rw [mulVec_smul]
  funext x
  simp only [Pi.smul_apply,smul_eq_mul]
  by_cases hx : negative x
  · rw [product,keep_apply _ hx]
    have e := full_row ha w ⟨x,hx⟩
    rw [hw] at e
    change count n * (Green.op a n *ᵥ extend w) x = 4 * amp x at e
    change _ = count n * amp x
    linear_combination count n / 4 * e
  rw [product_ok _ _ hx,supports_op _ (extend_ok _) _ hx,mul_zero,mul_zero]

end
end Theory.KitaevPauli.Ring.RowsLimit
