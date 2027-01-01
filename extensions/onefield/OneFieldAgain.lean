import OneFieldCross

/-!
# A negative local expectation forces a second root on one field line
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.OneField
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

variable {u v : Cube n → ℝ}

theorem inner (ht : 0 < t) (hr : 0 ≤ r) (hu : Good (D t n) u 0)
    (hv : Good (changeField t r n i) v s) : 0 < u ⬝ᵥ v := by
  obtain ⟨_,_,g⟩ := site_change ht hr n i
  exact Finset.sum_pos (fun x _ => mul_pos (hu.pos (site ht n).neg (site ht n).conn x)
    (hv.pos g.neg g.conn x)) Finset.univ_nonempty

theorem balance (ht : 0 < t) (hu : Good (D t n) u 0)
    (hv : Good (changeField t r n i) v s) :
    r * (u ⬝ᵥ (spin n i *ᵥ v)) = s * (u ⬝ᵥ v) := by
  have e := congrArg (fun w => u ⬝ᵥ w) hv.eig
  rw [changeField,add_mulVec,smul_mulVec,dotProduct_add,symm_dot (site ht n).dsym,hu.eig,
    zero_smul,zero_dotProduct,zero_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at e
  exact e

theorem another (ht : 0 < t) (hu : Good (D t n) u 0)
    (hl : u ⬝ᵥ (spin n i *ᵥ u) < 0) :
    ∃ r ∈ Ioc 0 (1-t), ∃ v, Good (changeField t r n i) v 0 ∧
      u ⬝ᵥ (spin n i *ᵥ v) = 0 := by
  let F (x : ℝ) := changeField t (2*x) n i
  let f (v : Cube n → ℝ) := u ⬝ᵥ (spin n i *ᵥ v)
  have hF : Continuous F := by unfold F changeField; fun_prop
  have hf : Continuous f := by
    have k : Continuous fun v => spin n i *ᵥ v := continuous_const.matrix_mulVec continuous_id
    exact continuous_finsetSum _ fun k' _ => continuous_const.mul ((continuous_apply k').comp k)
  have st (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      (F x)ᵀ = F x ∧ Neg (F x * F x) ∧ Conn (F x * F x) := by
    obtain ⟨_,_,g⟩ := site_change ht (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx.1) n i
    exact ⟨g.dsym,g.neg,g.conn⟩
  obtain ⟨_,_,g⟩ := site_change ht (by norm_num : (0:ℝ) ≤ 2) n i
  obtain ⟨v,s,hv⟩ := exists_good g.dsym g.neg g.conn
  have hr : 0 < f v := by
    have e := balance ht hu hv
    have z := mul_pos (exit_sign ht hv) (inner ht (by norm_num) hu hv)
    unfold f
    linarith only [e,z]
  have h0 : Good (F 0) u 0 := by simpa [F,changeField] using hu
  have h1 : Good (F 1) v s := by simpa [F] using hv
  obtain ⟨x,hx,w,a,hw,hz⟩ := cross hF hf st h0 h1 hl hr
  change Good (changeField t (2*x) n i) w a at hw
  change u ⬝ᵥ (spin n i *ᵥ w) = 0 at hz
  have e := balance ht hu hw
  have pos := mul_pos (by norm_num : (0:ℝ) < 2) hx.1
  have hpos := inner ht pos.le hu hw
  rw [hz,mul_zero] at e
  have ha := (mul_eq_zero.mp e.symm).resolve_right hpos.ne'
  subst a
  exact ⟨2*x,⟨pos,range_bound ht hw⟩,w,hw,hz⟩

end
end Theory.KitaevCut.OneField
