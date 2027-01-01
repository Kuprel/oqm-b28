import TiltFieldWeight

/-!
# Positive left and right eigenvectors along the entire ray
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.TiltField
open Matrix Filter Set Join KitaevLimit OneField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A B : Matrix ι ι ℝ}

omit [Fintype ι] in
theorem perturb (ha : Neg A) (hc : Conn A) (hb : Neg B) (hr : 0 ≤ r) :
    Neg (A + r • B) ∧ Conn (A + r • B) := by
  have le (x y : ι) (h : x ≠ y) : (A + r • B) x y ≤ A x y :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr (hb x y h))
  refine ⟨fun x y h => (le x y h).trans (ha x y h),?_⟩
  intro S hs h
  refine hc S hs fun x hx y hy => ?_
  by_cases he : x = y
  · exact he ▸ hx
  exact h _ hx y ((le x y he).trans_lt ((ha x y he).lt_of_ne hy)).ne

structure Ready (A : Matrix ι ι ℝ) : Prop where
  neg : Neg (A*A)
  conn : Conn (A*A)
  left : ∃ v r, Positive Aᵀ v r

variable [Nonempty ι]

theorem Ready.right (h : Ready A) : ∃ u s, Positive A u s :=
  positive_of_square h.neg h.conn

theorem Ready.ray (h : Ready A) {u v : ι → ℝ} (hu : Positive A u s)
    (hv : Positive A v r) : ∃ c : ℝ, 0 < c ∧ v = c • u := by
  obtain ⟨_,_,hw⟩ := h.left
  have e := (hv.same hw).trans (hu.same hw).symm
  subst r
  obtain ⟨c,hc⟩ := hu.square.span h.neg h.conn hv.square.eig
  obtain ⟨x⟩ := (inferInstance : Nonempty ι)
  refine ⟨c,?_,hc⟩
  have z := hv.pos x
  rw [hc,Pi.smul_apply,smul_eq_mul] at z
  exact pos_of_mul_pos_left z (hu.pos x).le

theorem Ready.unit (h : Ready A) :
    ∃ u s, Positive A u s ∧ u ⬝ᵥ u = 1 := by
  obtain ⟨u,s,hu⟩ := h.right
  have p := overlap hu.pos hu.pos
  let c := (Real.sqrt (u ⬝ᵥ u))⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c • u,s,⟨fun x => mul_pos hc (hu.pos x),?_⟩,?_⟩
  · rw [mulVec_smul,hu.eig,smul_comm]
  · rw [dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,← mul_assoc,← pow_two]
    unfold c
    rw [inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
end

theorem ready (ht : 0 < t) (hi : i < n) (hr : 0 ≤ r) : Ready (chargeAt t r n i) := by
  have h := site ht n
  have z := nonpositive t hi
  have e := perturb h.neg h.conn z hr
  rw [← square_linear] at e
  have l := perturb h.neg h.conn (show Neg (slopeAt t n i)ᵀ from
    fun x y he => z y x he.symm) hr
  have w : (chargeAt t r n i)ᵀ * (chargeAt t r n i)ᵀ =
      D t n * D t n + r • (slopeAt t n i)ᵀ := by
    rw [← transpose_mul,square_linear,transpose_add,transpose_mul,h.dsym,transpose_smul]
  rw [← w] at l
  exact ⟨e.1,e.2,positive_of_square l.1 l.2⟩

end
end Theory.KitaevCut.TiltField
