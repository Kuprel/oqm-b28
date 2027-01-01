import LowMirrorLinear

/-!
# A quadratic form with both endpoints adjusted for a spectral gap
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Theory.KitaevCut.LowMirror
open HalfCharge Turn Matrix Filter Set Join KitaevLimit OneField TiltField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j : ℕ} {t r s p : ℝ} {u v w z : Cube n → ℝ}

variable {c : ℝ}

def form (t c : ℝ) (i : ℕ) (u z : Cube n → ℝ) (Q : Mat n) :=
  let x := Q *ᵥ z
  let y := Q *ᵥ (small t n i *ᵥ z)
  (((n:ℝ)-1) • y + (c*localSlope u 0) • x) ⬝ᵥ
    (t • y + (1-t^2) • x)

theorem value (he : small t n i *ᵥ z = (-r) • z) (c : ℝ) (u : Cube n → ℝ) (Q : Mat n) :
    form t c i u z Q =
      (c*localSlope u 0 - ((n:ℝ)-1)*r) * (1-t^2-t*r) * ((Q *ᵥ z) ⬝ᵥ (Q *ᵥ z)) := by
  unfold form
  simp only [he,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul]
  ring

def checks (t c : ℝ) (i : ℕ) (u : Cube n → ℝ) (Q : Mat n) : Prop :=
  ∀ z, candidate t i u z → Q *ᵥ z ≠ 0 ∧ 0 ≤ form t c i u z Q

theorem witness (h : Selected t i u) :
    ∃ z, candidate t i u z ∧ ∃ r : ℝ, 0 < r ∧ t*r < 1-t^2 ∧
      small t n i *ᵥ z = (-r) • z ∧
      ∀ c, Gap t c u → c * localSlope u 0 < ((n:ℝ)-1) * r := by
  obtain ⟨r,hr,v,hv,ho⟩ := new_zero (pos h) (lt h) h.good (negative h)
  have a := inherited (pos h) (lt h) hv ho
  have e := forward (pos h) (lt h) (hv.eig.trans (zero_smul _ _))
  exact ⟨_,a,r,hr,eigen_range (pos h) h.start (lt h) a e,e,
    fun _ hc => lower h hc hr hv ho⟩

theorem fail (h : Selected t i u) :
    ∃ z, candidate t i u z ∧ ∀ c, Gap t c u → ∀ Q : Mat n, Q *ᵥ z ≠ 0 →
      form t c i u z Q < 0 := by
  obtain ⟨z,hz,r,_,hr,he,hl⟩ := witness h
  refine ⟨z,hz,?_⟩
  intro c hc Q hQ
  rw [value he]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr (hl c hc)) (sub_pos.mpr hr))
    ((dot_self_nonneg _).lt_of_ne fun a => hQ (dot_self_eq_zero' a.symm))

theorem no_checks (h : Selected t i u) (hc : Gap t c u) (Q : Mat n) : ¬ checks t c i u Q := by
  obtain ⟨z,hz,he⟩ := fail h
  intro a
  exact (he c hc Q (a z hz).1).not_ge (a z hz).2

end
end Theory.KitaevCut.LowMirror
