import TiltFieldCompact

/-!
# A zero of a linear observable on the positive ray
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

theorem middle (hb : 0 < b) (hF : Continuous F) (hf : Continuous f)
    (hom : ∀ c : ℝ, ∀ x, f (c • x) = c * f x)
    (st : ∀ r ∈ Icc (0:ℝ) b, Ready (F r))
    (hu : Positive (F 0) u s) (hv : Positive (F b) v t) (hl : f u < 0) (hr : 0 < f v) :
    ∃ r ∈ Ioo (0:ℝ) b, ∃ w a, Positive (F r) w a ∧ f w = 0 := by
  have l : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,hb.le⟩
  have r : b ∈ Icc 0 b := ⟨hb.le,le_rfl⟩
  have key := isPreconnected_closed_iff.mp (isPreconnected_Icc (a := (0:ℝ)) (b := b))
    (parts F b f (-1)) (parts F b f 1) (parts_closed hF hf b _) (parts_closed hF hf b _)
    (fun x hx => by
      obtain ⟨w,a,hw,h1⟩ := (st x hx).unit
      rcases le_total (f w) 0 with h | h
      · exact Or.inl (parts_mem F f hx hw h1 (by linarith))
      · exact Or.inr (parts_mem F f hx hw h1 (by linarith)))
    (by
      obtain ⟨w,a,hw,h1⟩ := (st 0 l).unit
      obtain ⟨c,hc,e⟩ := (st 0 l).ray hu hw
      refine ⟨0,l,parts_mem F f l hw h1 ?_⟩
      rw [e,hom]
      linarith only [mul_neg_of_pos_of_neg hc hl])
    (by
      obtain ⟨w,a,hw,h1⟩ := (st b r).unit
      obtain ⟨c,hc,e⟩ := (st b r).ray hv hw
      refine ⟨b,r,parts_mem F f r hw h1 ?_⟩
      rw [e,hom]
      linarith only [mul_pos hc hr])
  obtain ⟨_,hx,⟨⟨x,w⟩,⟨hw,hw'⟩,rfl⟩,⟨⟨y,z⟩,⟨hz,hz'⟩,e⟩⟩ := key
  simp only [mem_ofPred_eq] at e hx hw' hz'
  subst y
  have g := st x hx
  have hw0 := of_region g hw
  obtain ⟨c,hc,h⟩ := g.ray hw0 (of_region g hz)
  rw [h,hom] at hz'
  have h0 : f w = 0 := by
    have u0 : 0 ≤ c * f w := by linarith only [hz']
    have u1 := nonneg_of_mul_nonneg_right u0 hc
    linarith only [hw',u1]
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,w,_,hw0,h0⟩
  · rintro rfl
    obtain ⟨d,hd,he⟩ := g.ray hu hw0
    rw [he,hom] at h0
    exact (mul_neg_of_pos_of_neg hd hl).ne h0
  · rintro rfl
    obtain ⟨d,hd,he⟩ := g.ray hv hw0
    rw [he,hom] at h0
    exact (mul_pos hd hr).ne' h0
end

end
end Theory.KitaevCut.TiltField
