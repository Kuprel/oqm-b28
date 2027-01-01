import ForwardConclusion
import Kitaev.Half.Normalization

/-!
# Recovering a projection of trace two from two orthogonal vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.WalkGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ} {u v : ι → ℂ}

theorem project_fixed [DecidableEq ι] (hA : IsStarProjection A)
    (bounds : (1/60 : ℝ) • (1 - A) ≤ B) (hu : B *ᵥ u = 0) :
    A *ᵥ u = u := by
  have h := (Matrix.le_iff.mp bounds).dotProduct_mulVec_nonneg u
  let F := 1 - A
  have hf : Fᴴ = F := hA.one_sub.isSelfAdjoint
  have he : F * F = F := hA.one_sub.isIdempotentElem
  have hx : (star (F *ᵥ u)) ⬝ᵥ (F *ᵥ u) = star u ⬝ᵥ (F *ᵥ u) := by
    rw [star_mulVec,hf,← dotProduct_mulVec,mulVec_mulVec,he]
  rw [sub_mulVec,hu,smul_mulVec,zero_sub,dotProduct_neg,dotProduct_smul,
    ← hx,← Complex.coe_smul,smul_eq_mul,neg_nonneg] at h
  have hv := dotProduct_star_self_nonneg (F *ᵥ u)
  have hz := dotProduct_star_self_eq_zero.mp
    (le_antisymm (by
      apply Complex.le_def.mpr
      rw [Complex.le_def] at hv h
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
      exact ⟨by simp only [Complex.zero_re] at *; linarith [h.1],hv.2.symm⟩) hv)
  rwa [show F = 1 - A from rfl,sub_mulVec,one_mulVec,sub_eq_zero,eq_comm] at hz

def outer (u : ι → ℂ) := vecMulVec u (star u)

theorem outer_apply (u v : ι → ℂ) : outer u *ᵥ v = (star u ⬝ᵥ v) • u := by
  rw [outer,vecMulVec_mulVec]
  funext i
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem projection_trace (hA : IsStarProjection A) (htr : A.trace = 2)
    (hu : A *ᵥ u = u) (hv : A *ᵥ v = v) (uu : star u ⬝ᵥ u = 1)
    (uv : star u ⬝ᵥ v = 0) (vu : star v ⬝ᵥ u = 0)
    (vv : star v ⬝ᵥ v = (M:ℂ)) (hm : 0 < M) :
    A = outer u + ((M:ℂ)⁻¹) • outer v := by
  let Q := outer u + ((M:ℂ)⁻¹) • outer v
  have hx : (M : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hq : Qᴴ = Q := by simp [Q,outer,conjTranspose_vecMulVec]
  have he : Q *ᵥ u = u := by simp [Q,add_mulVec,smul_mulVec,outer_apply,uu,vu]
  have hf : Q *ᵥ v = v := by
    simp only [Q,add_mulVec,smul_mulVec,outer_apply,uv,vv,zero_smul,zero_add,
      smul_smul,inv_mul_cancel₀ hx,one_smul]
  have ht : Q.trace = 2 := by
    simp only [Q,outer,trace_add,trace_smul,trace_vecMulVec,smul_eq_mul]
    rw [dotProduct_comm u,dotProduct_comm v,uu,vv,inv_mul_cancel₀ hx]
    norm_num
  have ha : Aᴴ = A := hA.isSelfAdjoint
  have hd : A*A = A := hA.isIdempotentElem
  have h1 : A*Q = Q := by
    unfold Q outer
    rw [mul_add,mul_smul_comm,mul_vecMulVec,mul_vecMulVec,hu,hv]
  have h2 : Q*Q = Q := by
    change Q * (outer u + ((M:ℂ)⁻¹) • outer v) = _
    rw [mul_add,mul_smul_comm,outer,outer,mul_vecMulVec,mul_vecMulVec,he,hf]
    rfl
  have h3 : Q*A = Q := by
    simpa only [conjTranspose_mul,hq,ha] using congrArg Matrix.conjTranspose h1
  change A = Q
  apply sub_eq_zero.mp
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [conjTranspose_sub,ha,hq,mul_sub,sub_mul,sub_mul,hd,h1,h2,h3,sub_self,sub_zero,
    trace_sub,htr,ht,sub_self]

end
end Theory.KitaevPauli.Ring.WalkGap
