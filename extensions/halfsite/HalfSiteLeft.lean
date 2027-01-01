import HalfSiteRay

/-!
# The left zero eigenvector and its pairing with the positive right eigenvectors
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.HalfSite
open Matrix Filter Set Join KitaevLimit OneField Split TiltField Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

def dualRow (n i : ℕ) (u : Cube (n+1) → ℝ) := (embed n i)ᵀ *ᵥ u

theorem dual_pair (hi : i < n+1) (u v : Cube (n+1) → ℝ) :
    dualRow n i u ⬝ᵥ (take n i *ᵥ v) = u ⬝ᵥ (raise (n+1) i *ᵥ v) := by
  rw [dualRow,mulVec_transpose,← dotProduct_mulVec,mulVec_mulVec,HalfSite.split hi]

theorem dual_eigen (ht : 0 < t) (hi : i < n+1) {u : Cube (n+1) → ℝ}
    (hu : D t (n+1) *ᵥ u = 0) :
    (small t n i)ᵀ *ᵥ dualRow n i u = 0 := by
  rw [dualRow,mulVec_mulVec,← transpose_mul,← through ht hi,transpose_mul,
    (site ht (n+1)).dsym,← mulVec_mulVec,hu,mulVec_zero]

theorem dual_vanish {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {x y : ι → ℝ}
    (hy : Aᵀ *ᵥ y = 0) (hx : A *ᵥ x = s • x) (hs : s ≠ 0) :
    y ⬝ᵥ x = 0 := by
  have h : y ⬝ᵥ (A *ᵥ x) = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,hy,zero_dotProduct]
  rw [hx,dotProduct_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hs

theorem dual_strict (ht : 0 < t) (hi : i < n+1) {u : Cube (n+1) → ℝ}
    (hu : Good (D t (n+1)) u 0) (hl : u ⬝ᵥ (spin (n+1) i *ᵥ u) < 0) :
    (∀ j, 0 < (take n i *ᵥ u) j) ∧ small t n i *ᵥ (take n i *ᵥ u) = 0 ∧
    (small t n i)ᵀ *ᵥ dualRow n i u = 0 ∧ dualRow n i u ⬝ᵥ (take n i *ᵥ u) < 0 := by
  have hz : D t (n+1) *ᵥ u = 0 := by rw [hu.eig,zero_smul]
  have e := HalfSite.restrict ht hi (v := u) (s := 0) (by rw [hz,zero_smul])
  rw [zero_smul] at e
  have h := site ht (n+1)
  refine ⟨select_pos hi (hu.pos h.neg h.conn),e,dual_eigen ht hi hz,?_⟩
  rw [dual_pair hi]
  rw [TiltField.half hi] at hl
  exact neg_of_mul_neg_right hl (by norm_num)

end
end Theory.KitaevCut.HalfSite
