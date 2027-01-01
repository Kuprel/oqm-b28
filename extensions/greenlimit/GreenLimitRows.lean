import GreenLimitReal

/-!
# The scaled Hamiltonian in terms of pair flips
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

variable [NeZero N]

def part (a : ℝ) (i : Fin N) (u : Bits N → ℝ) (x : Bits N) : ℝ :=
  (((1-a)^2+a^2)/2 + a*(1-a)*z (x i)) * u x -
    a*(1-a+a*z (x i)) * u (pairFlip (i+1) x)

theorem part_eq (a : ℝ) (i : Fin N) (u : Bits N → ℝ) {x : Bits N} (hx : negative x) :
    (gauge x : ℂ) * (spinTerm i a *ᵥ signedLift u) x = (part a i u x : ℂ) := by
  have h (y : Bits N) : (gauge y : ℂ) * signedLift u y = (u y : ℂ) := by
    rw [signedLift,Complex.ofReal_mul,← mul_assoc,← Complex.ofReal_mul,gauge_sq]
    simp
  have hb := bond_action (i+1) (signedLift u) hx
  rw [h] at hb
  simp only [spinTerm,sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,
    Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Complex.real_smul,z_action]
  unfold part
  push_cast
  linear_combination
    ((((1-(a:ℂ))^2+(a:ℂ)^2)/2 + (a:ℂ)*(1-(a:ℂ))*z (x i))) * h x -
    ((a:ℂ)*(1-(a:ℂ)+(a:ℂ)*z (x i))) * hb

omit [NeZero N] in
theorem op_eq (a : ℝ) (u : Green.Vec n) {x : Green.Index n} (hx : negative x) :
    (Green.op a n *ᵥ u) x = 2 / a^2 * ∑ j, part a j u x := by
  rw [real_row,← spinSum_eq (by omega),spinSum,sum_mulVec,Finset.sum_apply]
  congr 1
  rw [Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
    congrArg Complex.re (part_eq a j u hx)

omit [NeZero N] in
theorem interpolate (u : Green.Vec n) {x : Green.Index n} (hx : negative x) :
    (Green.op (1/2) n *ᵥ u) x =
      10 * (Green.op (5/11) n *ᵥ u) x - 9 * (Green.op (9/20) n *ᵥ u) x +
        2/45 * ((n+3:ℕ):ℝ) * u x := by
  have e : 2/45 * ((n+3:ℕ):ℝ) * u x = ∑ _i : Fin (n+3), (2/45:ℝ)*u x := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin];ring
  rw [op_eq _ _ hx,op_eq _ _ hx,op_eq _ _ hx,e]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold part
  ring

end
end Theory.KitaevPauli.Ring.GreenLimit
