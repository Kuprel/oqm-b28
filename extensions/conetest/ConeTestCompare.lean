import SpliceInterval
import CutDirection

/-!
# A single nonnegative matrix for two independently chosen couplings
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.ConeTest
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u v : Cube n → ℝ} {X : Mat n} {x y d : ℝ}

def cover (a b : ℝ) (X : Mat n) (i j : Cube n) :=
  max ((arm a n * X) i j) ((arm b n * X) i j)

def Cert (a b : ℝ) (X : Mat n) :=
  (∀ i j, 0 ≤ X i j) ∧ ∀ i j, cover a b X i j + cover a b X j i < direction n i j

theorem shift (x y : ℝ) (n : ℕ) :
    arm x n = arm y n + (x-y) • direction n := by
  rw [arm,arm,affine x y]
  abel

theorem cap (hx : x ∈ Icc a b) (X : Mat n) (i j : Cube n) :
    (arm x n * X) i j ≤ cover a b X i j := by
  unfold cover
  rcases le_total 0 ((direction n * X) i j) with hh|hh
  · apply le_max_of_le_right
    rw [shift x b,add_mul,smul_mul_assoc,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) hh)
  apply le_max_of_le_left
  rw [shift x a,add_mul,smul_mul_assoc,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) hh)

theorem dot_positive (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    0 < u ⬝ᵥ v :=
  Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty

theorem bound (hx : 0 < x) (hX : ∀ i j, 0 ≤ X i j)
    (hv : 0 ≤ v) (hw : 0 ≤ arm x n *ᵥ u) :
    0 ≤ u ⬝ᵥ ((arm x n * X) *ᵥ v) := by
  rw [← mulVec_mulVec,symm_dot (has_site hx n).choose_spec.dsym]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hX i j) (hv j)))

theorem compare (ha : 0 < a) (he : Cert a b X) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hu' : 0 ≤ arm x n *ᵥ u) (hv' : 0 ≤ arm y n *ᵥ v) :
    0 < u ⬝ᵥ (direction n *ᵥ v) := by
  have h1 := bound (ha.trans_le hx.1) he.1 (fun i => (hv i).le) hu'
  have h2 := bound (ha.trans_le hy.1) he.1 (fun i => (hu i).le) hv'
  have hb : 0 ≤ u ⬝ᵥ (((arm x n * X) + (arm y n * X)ᵀ) *ᵥ v) := by
    rw [add_mulVec,dotProduct_add,mulVec_transpose,dotProduct_comm u (v ᵥ* _),
      ← dotProduct_mulVec]
    exact add_nonneg h1 h2
  refine hb.trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => ?_))
  apply mul_lt_mul_of_pos_left _ (hu i)
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => ?_)
  exact mul_lt_mul_of_pos_right
    ((add_le_add (cap hx X i j) (cap hy X j i)).trans_lt (he.2 i j)) (hv j)

theorem increase (ha : 0 < a) (he : Cert a b X) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x < y) (hu : Good (arm x n) u s) (hv : Good (arm y n) v t) :
    s < t := by
  have hx' := ha.trans_le hx.1
  have hy' := ha.trans_le hy.1
  have h1 := arm_positive hx' hu
  have h2 := arm_positive hy' hv
  have h := compare ha he hx hy h1 h2
    (by rw [hu.eig]; exact fun i => mul_nonneg (hx'.le.trans (signed_lower hx' hu)) (hu.nonneg i))
    (by rw [hv.eig]; exact fun i => mul_nonneg (hy'.le.trans (signed_lower hy' hv)) (hv.nonneg i))
  have hh : t * (u ⬝ᵥ v) = s * (u ⬝ᵥ v) + (y-x) * (u ⬝ᵥ (direction n *ᵥ v)) := by
    have hw := congrArg (fun w => u ⬝ᵥ w) hv.eig
    simp only [shift y x,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
      symm_dot (has_site hx' n).choose_spec.dsym,hu.eig,smul_dotProduct,smul_eq_mul] at hw
    exact hw.symm
  apply lt_of_mul_lt_mul_right _ (dot_positive h1 h2).le
  rw [hh]
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hxy) h)

theorem strict (ha : 0 < a) (he : Cert a b X) :
    StrictMonoOn (fun x => x * signal x n) (Icc a b) := by
  intro x hx y hy hxy
  obtain ⟨u,s,hu⟩ := exists_arm (ha.trans_le hx.1) n
  obtain ⟨v,t,hv⟩ := exists_arm (ha.trans_le hy.1) n
  change x * signal x n < y * signal y n
  rw [← signed_signal (ha.trans_le hx.1) hu, ← signed_signal (ha.trans_le hy.1) hv]
  exact increase ha he hx hy hxy hu hv

end
end Theory.KitaevCut.ConeTest
