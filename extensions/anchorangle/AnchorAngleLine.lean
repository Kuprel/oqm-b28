import AnchorAngleRaw

/-! Passing the homogeneous inequality between any two vectors on a kernel line. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.AnchorAngle
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

theorem multiple (ht : 0 < t) (hu : Good (D t n) u 0) (v : V n) (hv : D t n *ᵥ v = 0) :
    ∃ c : ℝ, v = c • u := by
  have st := site ht n
  have hp := hu.pos st.neg st.conn
  obtain ⟨x,_,least⟩ := Finset.exists_min_image Finset.univ (fun x => v x / u x)
    Finset.univ_nonempty
  let c := v x / u x
  refine ⟨c,sub_eq_zero.mp ?_⟩
  by_contra ne
  refine absurd (pos_of_nonneg st.neg st.conn (E := 0) (fun y => ?_) ne ?_ x) ?_
  · have := (le_div_iff₀ (hp y)).mp (least y (Finset.mem_univ _))
    simpa [c] using this
  · rw [mulVec_sub,← mulVec_mulVec,hv,mulVec_zero,mulVec_smul,hu.sq]
    simp
  · simp [c,div_mul_cancel₀ _ (hp x).ne']

theorem rescale (m n : ℕ) (u : V (n+1+m)) (c : ℝ) (z : PartialBasis.Label m n) :
    moment m n (c • u) z = c^2 * moment m n u z := by
  simp only [moment,PartialBasis.entryAt,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem kernel_good (ht : 0 < t) (det : (D t n).det = 0) :
    ∃ u, Good (D t n) u 0 := by
  obtain ⟨z,hz,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
  obtain ⟨u,s,hu⟩ := exists_good (site ht n).dsym (site ht n).neg (site ht n).conn
  have h0 : s = 0 := by
    have h := hu.least z
    rw [q,he,zero_dotProduct] at h
    have pos : 0 < z ⬝ᵥ z := (dot_self_nonneg z).lt_of_ne fun e =>
      hz (dot_self_eq_zero' e.symm)
    have j : s^2 ≤ 0 := nonpos_of_mul_nonpos_left h pos
    nlinarith
  exact ⟨u,h0 ▸ hu⟩

theorem negative_moment (m n : ℕ) (ht : 0 < t)
    (u : V (n+1+m)) (hu : D t (n+1+m) *ᵥ u = 0) (hc : ¬ check m n u) :
    ∃ v, Good (D t (n+1+m)) v 0 ∧ ∃ z, moment m n v z < 0 := by
  have hneg : ¬ ∀ z, 0 ≤ moment m n u z := fun h => hc (sufficient m n u h)
  push Not at hneg
  obtain ⟨z,hz⟩ := hneg
  have une : u ≠ 0 := by
    intro e
    rw [e] at hz
    simp [moment,PartialBasis.entryAt] at hz
  obtain ⟨v,hv⟩ := kernel_good ht (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u,une,hu⟩)
  obtain ⟨c,rfl⟩ := multiple ht hv u hu
  rw [rescale] at hz
  exact ⟨v,hv,z,lt_of_not_ge fun h => hz.not_ge (mul_nonneg (sq_nonneg c) h)⟩

end
end Theory.KitaevCut.AnchorAngle
