import WeakBondMatrix

/-! Positivity and connectivity at every link strength in (0,1]. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WeakBond
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h q : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap


theorem front_neg (ht : 0 < t) (hh : h ∈ Ioc (0:ℝ) 1) (n : ℕ) :
    Neg (link t h (n+1) 0 * link t h (n+1) 0) := by
  obtain ⟨_,_,g⟩ := site_change ht (sub_nonneg.mpr hh.2) n 0
  obtain ⟨_,_,k⟩ := site_change ht (by linarith [hh.1] : 0 ≤ 1+h) n 0
  rw [front_square]
  have op (x y : Cube n) : ((-2*t*h) • T n) x y ≤ 0 := by
    rw [Matrix.smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hh.1.le) ((site ht n).tpos x y)
  rintro (x|x) (y|y) hxy
  · have hne : x ≠ y := fun c => hxy (by rw [c])
    simpa [one_apply_ne hne] using g.neg x y hne
  · exact op x y
  · exact op x y
  · have hne : x ≠ y := fun c => hxy (by rw [c])
    simpa [one_apply_ne hne] using k.neg x y hne

theorem front_conn (ht : 0 < t) (hh : h ∈ Ioc (0:ℝ) 1) (n : ℕ) :
    Conn (link t h (n+1) 0 * link t h (n+1) 0) := by
  obtain ⟨_,_,g⟩ := site_change ht (sub_nonneg.mpr hh.2) n 0
  obtain ⟨_,_,k⟩ := site_change ht (by linarith [hh.1] : 0 ≤ 1+h) n 0
  rw [front_square]
  intro S hS hcl
  have cr {x y : Cube n} (hy : T n x y ≠ 0) :
      ((-2*t*h) • T n) x y ≠ 0 := by
    rw [Matrix.smul_apply,smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero (by linarith) hh.1.ne') hy
  have a1 {x : Cube n} (hx : Sum.inl x ∈ S) : ∃ y, Sum.inr y ∈ S := by
    obtain ⟨y, hy⟩ := T_row (site ht n) x
    exact ⟨y, hcl _ hx _ (cr hy)⟩
  have a2 {x : Cube n} (hx : Sum.inr x ∈ S) : ∃ y, Sum.inl y ∈ S := by
    obtain ⟨y, hy⟩ := T_row (site ht n) x
    exact ⟨y, hcl _ hx _ (cr hy)⟩
  have b1 {x : Cube n} (hx : Sum.inl x ∈ S) : Sum.inl ⁻¹' S = univ := by
    refine g.conn _ ⟨x,hx⟩ fun a ha b hb => ?_
    by_cases hab : a = b
    · rwa [← hab]
    · refine hcl _ ha _ ?_
      simpa [one_apply_ne hab] using hb
  have b2 {x : Cube n} (hx : Sum.inr x ∈ S) : Sum.inr ⁻¹' S = univ := by
    refine k.conn _ ⟨x,hx⟩ fun a ha b hb => ?_
    by_cases hab : a = b
    · rwa [← hab]
    · refine hcl _ ha _ ?_
      simpa [one_apply_ne hab] using hb
  have both : (∃ x, Sum.inl x ∈ S) ∧ ∃ y, Sum.inr y ∈ S := by
    obtain ⟨x|x,hx⟩ := hS
    · exact ⟨⟨x,hx⟩,a1 hx⟩
    · exact ⟨a2 hx,⟨x,hx⟩⟩
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := both
  refine eq_univ_of_forall ?_
  rintro (z|z)
  · exact (b1 hx ▸ mem_univ z : z ∈ Sum.inl ⁻¹' S)
  · exact (b2 hy ▸ mem_univ z : z ∈ Sum.inr ⁻¹' S)

end
end Theory.KitaevCut.WeakBond
