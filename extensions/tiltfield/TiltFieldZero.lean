import TiltFieldFar

/-!
# A negative local sign gives a new zero for the directed charge
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.TiltField
open Matrix Filter Set Join KitaevLimit OneField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

variable {u v : Cube n → ℝ}

theorem pair (ht : 0 < t) (hu : Good (D t n) u 0)
    (hv : Positive (chargeAt t r n i) v s) :
    r * (u ⬝ᵥ (raise n i *ᵥ v)) = s * (u ⬝ᵥ v) := by
  have e := congrArg (fun w => u ⬝ᵥ w) hv.eig
  rw [chargeAt,add_mulVec,smul_mulVec,dotProduct_add,symm_dot (site ht n).dsym,hu.eig,
    zero_smul,zero_dotProduct,zero_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at e
  exact e

theorem new_zero (ht : 0 < t) (hi : i < n) (hu : Good (D t n) u 0)
    (hl : u ⬝ᵥ (spin n i *ᵥ u) < 0) :
    ∃ r > 0, ∃ v, Positive (chargeAt t r n i) v 0 ∧ u ⬝ᵥ (raise n i *ᵥ v) = 0 := by
  obtain ⟨b,hb,v,s,hv,hs⟩ := far ht hi
  let F (x : ℝ) := chargeAt t x n i
  let f (v : Cube n → ℝ) := u ⬝ᵥ (raise n i *ᵥ v)
  have hF : Continuous F := by unfold F chargeAt; fun_prop
  have hf : Continuous f := by
    have k : Continuous fun v => raise n i *ᵥ v := continuous_const.matrix_mulVec continuous_id
    exact continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp k)
  have hom (c : ℝ) (x : Cube n → ℝ) : f (c • x) = c * f x := by
    unfold f
    rw [mulVec_smul,dotProduct_smul,smul_eq_mul]
  have hp := hu.pos (site ht n).neg (site ht n).conn
  have h0 : Positive (F 0) u 0 := ⟨hp,by simpa [F,chargeAt] using hu.eig⟩
  have hx : f u < 0 := by
    rw [half hi] at hl
    exact neg_of_mul_neg_right hl (by norm_num)
  have hr : 0 < f v := by
    apply pos_of_mul_pos_right _ hb.le
    exact (pair ht hu hv).symm ▸ mul_pos hs (overlap hv.pos hp)
  obtain ⟨r,hrb,w,a,hw,hz⟩ :=
    middle hb hF hf hom (fun _ h => ready ht hi h.1) h0 hv hx hr
  have z := pair ht hu hw
  change u ⬝ᵥ (raise n i *ᵥ w) = 0 at hz
  rw [hz,mul_zero] at z
  have ha := (mul_eq_zero.mp z.symm).resolve_right (overlap hw.pos hp).ne'
  subst a
  exact ⟨r,hrb.1,w,hw,hz⟩

theorem null (hv : Positive (chargeAt t r n i) v 0) :
    (D t n * D t n + r • slopeAt t n i) *ᵥ v = 0 := by
  rw [← square_linear,hv.square.eig,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_smul]

end
end Theory.KitaevCut.TiltField
