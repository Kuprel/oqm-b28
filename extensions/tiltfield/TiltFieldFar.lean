import TiltFieldMiddle

/-!
# The signed eigenvalue becomes positive at a finite field strength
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
  {A : Matrix ι ι ℝ} {F : ℝ → Matrix ι ι ℝ} {b : ℝ} {u v : ι → ℝ}
  {f : (ι → ℝ) → ℝ}

variable [Nonempty ι]

omit [DecidableEq ι] in
theorem large (A B : Matrix ι ι ℝ) (w : ι → ℝ) (hw : ∀ i, 0 < (B *ᵥ w) i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, w i < ((A + r • B) *ᵥ w) i := by
  let f := fun i => (w i - (A *ᵥ w) i) / ((B *ᵥ w) i)
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨|f k|+1,by positivity,fun i => ?_⟩
  have lt : f i < |f k|+1 := by linarith only [hk i (Finset.mem_univ i),le_abs_self (f k)]
  have h := (div_lt_iff₀ (hw i)).mp lt
  rw [add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [h]

theorem beyond (h : Ready A) (hv : Positive A v s)
    (hu : ∀ i, 0 < u i) (hw : ∀ i, u i < ((A*A) *ᵥ u) i) : 1 < s^2 := by
  obtain ⟨w,r,g⟩ := h.left
  have eq := hv.same g
  subst r
  have gw : Positive (A*A)ᵀ w (s^2) := by rw [transpose_mul]; exact g.square
  have e : w ⬝ᵥ u < w ⬝ᵥ ((A*A) *ᵥ u) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => mul_lt_mul_of_pos_left (hw i) (g.pos i))
  rw [gw.left] at e
  exact lt_of_mul_lt_mul_right (by simpa only [one_mul] using e) (overlap hu g.pos).le
end

theorem vacuum (ht : 0 < t) {v : Cube n → ℝ}
    (h : Positive (chargeAt t r n i) v s) : t-1 ≤ s := by
  obtain ⟨h1,h2⟩ := vac_row ht n
  have m : D t n (vac n) (vac n) * v (vac n) ≤ (D t n *ᵥ v) (vac n) := by
    change _ ≤ ∑ y, D t n (vac n) y * v y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (vac n))]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun y hy =>
      mul_nonneg (h2 y (Finset.ne_of_mem_erase hy)) (h.pos y).le)
  have w : (raise n i *ᵥ v) (vac n) = 0 := by
    change ∑ y, raise n i (vac n) y * v y = 0
    simp [row_zero]
  have e := congrFun h.eig (vac n)
  rw [chargeAt,add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,w,mul_zero,add_zero] at e
  rw [e,h1] at m
  exact le_of_mul_le_mul_right m (h.pos _)

theorem far (ht : 0 < t) (hi : i < n) :
    ∃ r : ℝ, 0 < r ∧ ∃ v s, Positive (chargeAt t r n i) v s ∧ 0 < s := by
  obtain ⟨w,hp,hq⟩ := weight ht hi
  obtain ⟨r,hr,hw⟩ := large (D t n * D t n) (slopeAt t n i) w hq
  have h := ready ht hi hr.le
  obtain ⟨v,s,hv⟩ := h.right
  rw [← square_linear] at hw
  have hh := beyond h hv hp hw
  refine ⟨r,hr,v,s,hv,?_⟩
  by_contra! hn
  have hs : -1 < s := by linarith only [ht,vacuum ht hv]
  nlinarith

end
end Theory.KitaevCut.TiltField
