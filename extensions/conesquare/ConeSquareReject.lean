import ConeSquareRows

/-!
# A negative vector test for the original comparison
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.ConeSquare
open InverseCone ConeWeights KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {r v : ι → ℝ}
variable {n m k : ℕ} {b t α β p : ℝ}

variable [DecidableEq ι]

def clip (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => if i = j then M i j else min (M i j) 0

omit [Fintype ι] in
theorem clip_le (M : Matrix ι ι ℝ) (i j : ι) : clip M i j ≤ M i j := by
  unfold clip
  split
  · exact le_rfl
  exact min_le_left _ _

omit [Fintype ι] in
theorem clip_symm {M : Matrix ι ι ℝ} (h : ∀ i j, M i j = M j i) :
    ∀ i j, clip M i j = clip M j i := by
  intro i j
  by_cases e : i = j
  · subst j; rfl
  simp only [clip,ite_eq_right e,ite_eq_right (Ne.symm e),h i j]

theorem clip_rows {w : ι → ℝ} {M : Matrix ι ι ℝ}
    (hw : ∀ i, 0 < w i) (hs : ∀ i j, M i j = M j i)
    (h : ∀ i, 0 ≤ (clip M *ᵥ w) i) : Rows (clip M) w := by
  refine ⟨hw,clip_symm hs,?_,h⟩
  intro i j e
  rw [clip,ite_eq_right e]
  exact min_le_right _ _

omit [Fintype ι] [DecidableEq ι] in
theorem symm_swap (r : ι → ℝ) (A : Matrix ι ι ℝ) (i j : ι) :
    symmEntry r A i j = symmEntry r A j i := add_comm _ _

theorem fits_of_test {w : ι → ℝ} (p : ι) (hp : 0 < symmEntry r A p p)
    (hw : ∀ i, 0 < w i) (h : ∀ i, 0 ≤ (clip (remainder r A p) *ᵥ w) i) :
    Fits r A := by
  have hs : ∀ i j, remainder r A p i j = remainder r A p j i := by
    intro i j
    unfold remainder
    rw [symm_swap r A i j,mul_comm (pivot r A p i)]
  exact fits_of_pivot p hp (clip_rows hw hs h) (clip_le _)

/-- This checks a particular matrix coefficient. A negative test
rules out all positive scalings for the old row comparison. -/
theorem reject (hv : ∀ i, 0 ≤ v i)
    (h : v ⬝ᵥ (clip (Matrix.of (symmEntry r A)) *ᵥ v) < 0) :
    ¬ Dominates r A := by
  intro hi
  obtain ⟨Z,w,hw,hs,hn,hb,hu⟩ := hi
  let M := clip (Matrix.of (symmEntry r A))
  have hM : ∀ i j, M i j = M j i :=
    clip_symm (fun i j => symm_swap _ _ i j)
  have hZ (i j : ι) : Z i j ≤ M i j := by
    simp only [M,clip,of_apply]
    split
    · exact hb i j
    next e => exact le_min (hb i j) (hn i j e)
  have hD : Dominates (fun _ => 1) M := by
    refine ⟨(2:ℝ) • Z,w,hw,?_,?_,?_,?_⟩
    · intro i j
      simp only [Matrix.smul_apply,hs i j]
    · intro i j e
      simp only [Matrix.smul_apply,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hn i j e)
    · intro i j
      simp only [Matrix.smul_apply,smul_eq_mul,one_mul,hM j i]
      linarith only [hZ i j]
    · intro i
      rw [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
      exact mul_nonneg (by norm_num) (hu i)
  exact h.not_ge (by simpa only [dotProduct,one_mul] using hD.nonneg hv)

end
end Theory.KitaevPauli.Ring.ConeSquare
