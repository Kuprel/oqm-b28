import ReturnStrict

/-!
# The skew part of the two-parameter charge
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Qubit (σz)

def skew (N : ℕ) : Register N := Complex.I • cComb (fun _ => 1 : Fin N → ℝ)

theorem skew_sum (N : ℕ) :
    skew N = ∑ j : Fin N, Complex.I • c j := by
  simp [skew,cComb,Finset.smul_sum]

theorem skew_star (N : ℕ) : (skew N)ᴴ = -skew N := by
  rw [skew,conjTranspose_smul,cComb_herm,Complex.star_def,Complex.conj_I,neg_smul]

theorem skew_sq (N : ℕ) :
    skew N * skew N = (-(N : ℂ)) • (1 : Register N) := by
  rw [skew,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,cComb_sq,smul_smul]
  simp

theorem skew_site (i : Fin N) : Complex.I • c i = onSite i σz * b i := by
  rw [show onSite i σz = -(Complex.I • (b i * c i)) by rw [site_sign,neg_neg],
    neg_mul,smul_mul_assoc,mul_assoc,cb_anti,mul_neg,← mul_assoc,b_sq,one_mul,smul_neg,neg_neg]

theorem skew_action (w : Bits N → ℂ) (x : Bits N) :
    (skew N *ᵥ w) x = ∑ j, (z (x j) : ℂ) * (b j *ᵥ w) x := by
  simp only [skew_sum,sum_mulVec,Finset.sum_apply,skew_site,← mulVec_mulVec,z_action]

variable [NeZero N]

def flux (N : ℕ) [NeZero N] : Register N := ∑ i : Fin N, b i * b (i+1)

theorem skew_local (i j : Fin N) :
    let f := (1 - (α : ℂ)) • b i + (Complex.I * α) • (b i * b (i+1) * c i)
    f * (Complex.I • c j) + (Complex.I • c j) * f =
    if i = j then (-(2 * (α:ℂ))) • (b i * b (i+1)) else 0 := by
  have h : c j * (b i * b (i+1) * c i) = b i * b (i+1) * (c j * c i) := by
    rw [← mul_assoc,← mul_assoc,cb_anti,neg_mul,mul_assoc (b i),cb_anti,
      mul_neg,neg_neg,← mul_assoc,mul_assoc]
  dsimp only
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,h,cb_anti,smul_smul,smul_neg]
  by_cases he : i=j
  · subst j
    rw [ite_eq_left rfl,mul_assoc (b i * b (i+1)) (c i) (c i),c_sq,mul_one]
    have e : Complex.I * (Complex.I * (α:ℂ)) = -(α:ℂ) := by
      rw [← mul_assoc,Complex.I_mul_I,neg_one_mul]
    rw [smul_add,smul_smul,smul_smul,e,mul_comm (Complex.I*(α:ℂ)) Complex.I,e]
    module
  rw [ite_eq_right he,mul_assoc (b i * b (i+1)) (c i) (c j),c_anti he,mul_neg,smul_neg]
  module

theorem skew_cross (α : ℝ) (N : ℕ) [NeZero N] :
    charge N α * skew N + skew N * charge N α =
      (-(2*(α:ℂ))) • flux N := by
  rw [skew_sum,charge,Finset.sum_mul_sum,Finset.sum_mul_sum,Finset.sum_comm (s := Finset.univ)
    (f := fun j i => Complex.I • c j * _),← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib,skew_local,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    flux,Finset.smul_sum]

end
end Theory.KitaevPauli.Ring.Duo
