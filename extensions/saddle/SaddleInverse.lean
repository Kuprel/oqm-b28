import SaddleLimit

/-!
# An inverse from convergence to a projection
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Saddle
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ} {l : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {P X : Matrix ι ι ℝ}

def shift (P X : Matrix ι ι ℝ) := 1 - P + X

theorem shift_det (hx : X * P = X) (hi : X * X = X)
    (hp : Tendsto (fun j : ℕ => P^j) atTop (𝓝 X)) :
    IsUnit (shift P X).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y h
  let v := x - y
  have hv : shift P X *ᵥ v = 0 := by rw [show v = x-y from rfl,mulVec_sub,h,sub_self]
  have hz : X *ᵥ v = 0 := by
    have hl : X * shift P X = X := by
      rw [shift,mul_add,mul_sub,mul_one,hx,hi,sub_self,zero_add]
    have H := congrArg (fun w => X *ᵥ w) hv
    simpa only [mulVec_mulVec,hl,mulVec_zero] using H
  rw [shift,add_mulVec,sub_mulVec,one_mulVec,hz,add_zero,sub_eq_zero] at hv
  have ht : Tendsto (fun j : ℕ => P^j *ᵥ v) atTop (𝓝 v) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    induction j with
    | zero => simp
    | succ j ih => simp only [pow_succ,← mulVec_mulVec,← hv]; exact ih
  have hc : Continuous (fun M : Matrix ι ι ℝ => M *ᵥ v) :=
    continuous_id.matrix_mulVec continuous_const
  exact sub_eq_zero.mp ((tendsto_nhds_unique ht ((hc.tendsto X).comp hp)).trans hz)

theorem inv_continuous (h : IsUnit P.det) : ContinuousAt Inv.inv P := by
  apply continuousAt_matrix_inv
  rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_id.inv₀ (show id P.det ≠ 0 from h.ne_zero)

theorem solve_shift {S : Matrix ι ι ℝ} (hx : X * P = X) (hi : X * X = X)
    (hd : IsUnit (shift P X).det) (hs : X * S = 0) :
    X * ((shift P X)⁻¹ * S) = 0 ∧
    P * ((shift P X)⁻¹ * S) + S = (shift P X)⁻¹ * S := by
  let W := (shift P X)⁻¹ * S
  have h : shift P X * W = S := by
    unfold W
    rw [← mul_assoc,Matrix.mul_nonsing_inv _ hd,one_mul]
  have hl : X * shift P X = X := by
    rw [shift,mul_add,mul_sub,mul_one,hx,hi,sub_self,zero_add]
  have hz : X * W = 0 := by
    have H := congrArg (fun L => X * L) h
    change X * (shift P X * W) = X * S at H
    rwa [← mul_assoc,hl,hs] at H
  rw [shift,add_mul,sub_mul,one_mul,hz,add_zero] at h
  exact ⟨hz,(add_comm _ _).trans (eq_sub_iff_add_eq.mp h.symm)⟩

end
end Theory.KitaevCut.Saddle
