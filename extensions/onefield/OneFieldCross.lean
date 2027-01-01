import OneFieldEnd

/-!
# An intermediate value theorem for overlaps of positive ground vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.OneField
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A : Matrix ι ι ℝ} {u v : ι → ℝ}

theorem unique (h : Aᵀ = A) (hn : Neg (A*A)) (hc : Conn (A*A))
    (hu : Good A u s) (hv : Good A v r) : u = v := by
  have hp := hu.pos hn hc
  have hr := eig_unique h hp hv.nonneg hv.ne hu.eig hv.eig
  subst r
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image Finset.univ (fun x => v x / u x) Finset.univ_nonempty
  let c := v x / u x
  have hw : v - c • u = 0 := by
    by_contra hne
    refine absurd (pos_of_nonneg hn hc (E := s^2) (fun y => ?_) hne ?_ x) ?_
    · have := (le_div_iff₀ (hp y)).mp (hx y (Finset.mem_univ _))
      simpa [c] using this
    · rw [mulVec_sub,mulVec_smul,hv.sq,hu.sq,smul_sub,smul_comm c]
    · have a : v x - c * u x = 0 := by
        simp only [c]; rw [div_mul_cancel₀ _ (hp x).ne', sub_self]
      simp [a]
  have h1 := hv.unit
  rw [sub_eq_zero.mp hw,dotProduct_smul,smul_dotProduct,hu.unit,smul_eq_mul,smul_eq_mul] at h1
  have h2 : 0 < c := div_pos (hv.pos hn hc x) (hp x)
  have h3 : c = 1 := by nlinarith
  simpa [h3] using (sub_eq_zero.mp hw).symm

variable {F : ℝ → Matrix ι ι ℝ} {f : (ι → ℝ) → ℝ}

def side (F : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) (c : ℝ) :=
  Prod.fst '' (zone F 0 ∩ {p | 0 ≤ c * f p.2})

omit [Nonempty ι] in
theorem side_closed (hF : Continuous F) (hf : Continuous f) (c : ℝ) :
    IsClosed (side F f c) := by
  have z := (zone_compact hF 0).inter_right
    (isClosed_le (continuous_const (y := (0 : ℝ))) ((continuous_const (y := c)).mul (hf.comp continuous_snd)))
  exact (z.image continuous_fst).isClosed

omit [Nonempty ι] in
theorem side_mem (F : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ)
    {c : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : Good (F t) u s)
    (h : 0 ≤ c * f u) : t ∈ side F f c :=
  ⟨(t,u),⟨⟨ht,by simpa only [hu.value] using hu,by simp⟩,h⟩,rfl⟩

theorem cross (hF : Continuous F) (hf : Continuous f)
    (st : ∀ r ∈ Icc (0:ℝ) 1, (F r)ᵀ = F r ∧ Neg (F r * F r) ∧ Conn (F r * F r))
    (hu : Good (F 0) u s) (hv : Good (F 1) v t) (hl : f u < 0) (hr : 0 < f v) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∃ w a, Good (F r) w a ∧ f w = 0 := by
  have key := isPreconnected_closed_iff.mp (isPreconnected_Icc (a := (0:ℝ)) (b := 1))
    (side F f (-1)) (side F f 1) (side_closed hF hf _) (side_closed hF hf _)
    (fun x hx => by
      obtain ⟨g,h,k⟩ := st x hx
      obtain ⟨w,a,hw⟩ := exists_good g h k
      rcases le_total (f w) 0 with h | h
      · exact Or.inl (side_mem F f hx hw (by linarith))
      · exact Or.inr (side_mem F f hx hw (by linarith)))
    ⟨0,by simp,side_mem F f (by simp) hu (by linarith)⟩
    ⟨1,by simp,side_mem F f (by simp) hv (by linarith)⟩
  obtain ⟨_, hx, ⟨⟨x,w⟩, ⟨⟨-, hw, -⟩, hw'⟩, rfl⟩,
    ⟨⟨y,z⟩, ⟨⟨-, hz, -⟩, hz'⟩, e⟩⟩ := key
  simp only [mem_ofPred_eq] at e hx hw hz hw' hz'
  subst y
  obtain ⟨g,h,k⟩ := st x hx
  have eq := unique g h k hw hz
  subst z
  have h0 : f w = 0 := by linarith only [hw',hz']
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,w,_,hw,h0⟩
  · rintro rfl
    exact hl.ne ((congrArg f (unique g h k hu hw)).trans h0)
  · rintro rfl
    exact hr.ne' ((congrArg f (unique g h k hv hw)).trans h0)
end

end
end Theory.KitaevCut.OneField
