import WeakBondSign

/-! Negative bond expectation forces a second zero with a weaker bond. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WeakBond
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h q : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap


theorem inner (ht : 0 < t) (hh : h ∈ Ioc (0:ℝ) 1) (idx : i < n)
    (hu : Good (D t n) u 0) (hv : Good (link t h n i) v s) : 0 < u ⬝ᵥ v := by
  obtain ⟨_,g⟩ := lift ht hh idx
  exact Finset.sum_pos (fun x _ => mul_pos (hu.pos (site ht n).neg (site ht n).conn x)
    (hv.pos g.neg g.conn x)) Finset.univ_nonempty

theorem balance (ht : 0 < t) (hu : Good (D t n) u 0)
    (hv : Good (link t h n i) v s) :
    (1-h) * (u ⬝ᵥ (skip n i *ᵥ v)) = s * (u ⬝ᵥ v) := by
  have e := congrArg (fun w => u ⬝ᵥ w) hv.eig
  rw [link,add_mulVec,smul_mulVec,dotProduct_add,symm_dot (site ht n).dsym,hu.eig,
    zero_smul,zero_dotProduct,zero_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at e
  exact e

theorem another (ht : 0 < t) (ht1 : t < 1) (idx : i < n)
    (hu : Good (D t n) u 0) (bad : u ⬝ᵥ (skip n i *ᵥ u) < 0) :
    ∃ h ∈ Ioo t 1, 2*t^2 ≤ h^2 ∧ ∃ v, Good (link t h n i) v 0 ∧
      u ⬝ᵥ (skip n i *ᵥ v) = 0 := by
  let a (x : ℝ) := 1-(1-t)*x
  let F (x : ℝ) := link t (a x) n i
  let f (v : V n) := u ⬝ᵥ (skip n i *ᵥ v)
  have hF : Continuous F := by unfold F link a; fun_prop
  have hf : Continuous f := by
    have k : Continuous fun v => skip n i *ᵥ v := continuous_const.matrix_mulVec continuous_id
    exact continuous_finsetSum _ fun k' _ => continuous_const.mul ((continuous_apply k').comp k)
  have bound (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : a x ∈ Ioc (0:ℝ) 1 := by
    unfold a
    constructor <;> nlinarith [hx.1,hx.2]
  have st (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      (F x)ᵀ = F x ∧ Neg (F x * F x) ∧ Conn (F x * F x) := by
    obtain ⟨_,g⟩ := lift ht (bound x hx) idx
    exact ⟨g.dsym,g.neg,g.conn⟩
  have hhi : t ∈ Ioc (0:ℝ) 1 := ⟨ht,ht1.le⟩
  obtain ⟨_,g⟩ := lift ht hhi idx
  obtain ⟨v,s,hv⟩ := exists_good g.dsym g.neg g.conn
  have hr : 0 < f v := by
    have e := balance ht hu hv
    have z := mul_pos (positive ht hhi idx (by nlinarith) hv) (inner ht hhi idx hu hv)
    exact pos_of_mul_pos_right (z.trans_eq e.symm : 0 < (1-t) * f v) (sub_nonneg.mpr ht1.le)
  have h0 : Good (F 0) u 0 := by simpa [F,a,full] using hu
  have h1 : Good (F 1) v s := by simpa [F,a] using hv
  obtain ⟨x,hx,w,r,hw,hz⟩ := OneField.cross hF hf st h0 h1 bad hr
  change Good (link t (a x) n i) w r at hw
  change u ⬝ᵥ (skip n i *ᵥ w) = 0 at hz
  have e := balance ht hu hw
  have hpos := inner ht (bound x ⟨hx.1.le,hx.2.le⟩) idx hu hw
  rw [hz,mul_zero] at e
  have hr0 := (mul_eq_zero.mp e.symm).resolve_right hpos.ne'
  subst r
  refine ⟨a x,?_,needed ht idx hw,w,hw,hz⟩
  unfold a
  constructor <;> nlinarith [hx.1,hx.2]

end
end Theory.KitaevCut.WeakBond
