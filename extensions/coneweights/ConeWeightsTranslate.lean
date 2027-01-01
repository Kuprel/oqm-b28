import ConeWeightsRows
import Kitaev.GroundMomentum

/-!
# Absolute amplitudes are constant on cyclic orbits
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.ConeWeights
open InverseCone KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

open KitaevStrict

variable {N : ℕ} [NeZero N] {v : Bits N → ℂ} {E : ℝ}

theorem shift_entry {i : ℤ} {x y : Bits N}
    (h : (JW.rotate N i).val x y ≠ 0) (j : Fin N) :
    y j = x ((i : Fin N)+j) := by
  have diag (k : ℤ) : JW.Z N k = -diagonal (fun v => (z (v (k : Fin N)) : ℂ)) := by
    rw [site_reflection]
    congr 1
    apply mulVec_injective
    funext v a
    rw [z_action, mulVec_diagonal]
  have w := JW.tZ (N := N) i j
  change Unitary.conjStarAlgAut ℂ _ (JW.rotate N i) (JW.Z N j) = JW.Z N (i+j) at w
  have e : (JW.rotate N i).val * JW.Z N j =
      JW.Z N (i+j) * (JW.rotate N i).val := by
    rw [← w, Unitary.conjStarAlgAut_apply, mul_assoc _ (star _),
      Unitary.coe_star_mul_self, mul_one]
  rw [diag, diag, mul_neg, neg_mul, neg_inj] at e
  have a := congrArg (fun B : Register N => B x y) e
  rw [mul_diagonal, diagonal_mul, Int.cast_add, Int.cast_natCast, Fin.cast_val_eq_self,
    mul_comm (↑(z _):ℂ)] at a
  have b := Complex.ofReal_injective (mul_left_cancel₀ h a)
  generalize y j = f, x ((i : Fin N)+j) = g at b ⊢
  fin_cases f <;> fin_cases g <;> norm_num [z] at *

theorem shift_norm {i : ℤ} {x y : Bits N} (he : ∀ j, y j = x ((i : Fin N)+j))
    (v : Bits N → ℂ) :
    ‖((JW.rotate N i).val *ᵥ v) x‖ = ‖v y‖ := by
  let U := (JW.rotate N i).val
  have zero (a : Bits N) (_ : a ∈ Finset.univ) (hne : a ≠ y) : U x a = 0 := by
    by_contra h
    exact hne (funext fun j => (shift_entry (i := i) h j).trans (he j).symm)
  have u : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have e := congrArg (fun B : Register N => B x x) u
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem y (Finset.mem_univ _)
    (fun a ha h => mul_eq_zero_of_left (zero a ha h) _),conjTranspose_apply,Matrix.one_apply_eq] at e
  have t := congrArg norm e
  rw [norm_mul,norm_star,norm_one] at t
  have h : ‖U x y‖ = 1 := by nlinarith [norm_nonneg (U x y)]
  change ‖∑ a, U x a * v a‖ = _
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _)
    (fun a ha ne => mul_eq_zero_of_left (zero a ha ne) _),norm_mul,h,one_mul]

theorem ground_shift (hN : 2 < N) (ha : α ∈ Ioo (0:ℝ) (1/2)) (hE : ground N α E)
    (hv : v ∈ eigenspace N α E) (hp : 0 < nsq v)
    {i : ℤ} {x y : Bits N} (he : ∀ j, y j = x ((i : Fin N)+j)) : ‖v y‖ = ‖v x‖ := by
  obtain ⟨c,hc⟩ := rotation_ground hN ha hE i
  let U := (JW.rotate N i).val
  have id : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hn : nsq (U *ᵥ v) = nsq v := by
    apply Complex.ofReal_injective
    rw [← nsq_star, ← nsq_star, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, id,
      one_mulVec]
  rw [show U *ᵥ v = c • v from hc v hv,nsq_smul] at hn
  have hh : ‖c‖^2 = 1 := mul_right_cancel₀ hp.ne' (by rw [hn,one_mul])
  have h : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
  rw [← shift_norm he v,hc v hv,Pi.smul_apply,smul_eq_mul,norm_mul,h,one_mul]

end
end Theory.KitaevPauli.Ring.ConeWeights
