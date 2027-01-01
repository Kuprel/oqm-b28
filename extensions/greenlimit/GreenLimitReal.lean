import GreenCheck
import ConeLimitRow

/-!
# Real matrix actions on the odd sector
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

theorem real_row (a : ℝ) (v : Green.Vec n) (x : Green.Index n) :
    (Green.op a n *ᵥ v) x =
      2/a^2 * (gauge x * ((hamiltonian (n+3) a *ᵥ signedLift v) x).re) := by
  rw [Green.op,smul_mulVec,Pi.smul_apply,smul_eq_mul]
  congr 1
  simp only [mulVec,dotProduct,of_apply,Complex.re_sum,signedLift,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem even_action (a : ℝ) (hv : Green.Supported v) {x : Green.Index n}
    (hx : ¬ negative x) :
    (hamiltonian (n+3) a *ᵥ signedLift v) x = 0 := by
  rw [hamiltonian,pow_two,smul_mulVec,← mulVec_mulVec,Pi.smul_apply]
  have hf : (charge (n+3) a *ᵥ charge (n+3) a *ᵥ signedLift v) x = 0 := by
    apply ConeLimit.charge_zero
    intro i
    apply ConeLimit.charge_zero
    intro j
    have hh : ¬ negative (flip j (flip i x)) := by simpa [negative] using hx
    simp [signedLift,hv _ hh]
  rw [hf,smul_zero]

theorem supports_op (a : ℝ) (hv : Green.Supported v) :
    Green.Supported (Green.op a n *ᵥ v) := by
  intro x hx
  rw [real_row,even_action a hv hx]
  simp

theorem op_symm (a : ℝ) (n : ℕ) : (Green.op a n)ᵀ = Green.op a n := by
  have h : (hamiltonian (n+3) a)ᴴ = hamiltonian (n+3) a := by
    rw [hamiltonian,pow_two,conjTranspose_smul,conjTranspose_mul,charge_herm (by omega)]
    simp
  ext x y
  have e := congrArg Complex.re (congrFun (congrFun h x) y)
  simp only [conjTranspose_apply,Complex.star_def,Complex.conj_re] at e
  simp only [Green.op,transpose_apply,Matrix.smul_apply,of_apply,e,smul_eq_mul]
  ring

theorem paired {P : Green.Mat n} (h : Pᵀ = P) (u v : Green.Vec n) :
    u ⬝ᵥ P *ᵥ v = (P *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec,← mulVec_transpose,h]

def keep (u : Green.Vec n) : Green.Vec n := fun x => if negative x then u x else 0

theorem keep_ok (v : Green.Vec n) : Green.Supported (keep v) :=
  fun _ hx => ite_eq_right hx

theorem keep_apply (v : Green.Vec n) {x : Green.Index n} (hx : negative x) :
    keep v x = v x := ite_eq_left hx

theorem keep_dot (hu : Green.Supported u) (v : Green.Vec n) :
    u ⬝ᵥ keep v = u ⬝ᵥ v := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : negative x
  · rw [keep_apply _ hx]
  rw [hu x hx,zero_mul,zero_mul]

end
end Theory.KitaevPauli.Ring.GreenLimit
