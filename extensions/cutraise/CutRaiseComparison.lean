import CutRaiseBox

/-!
# A one-sided bound at two couplings controls signed ground energies
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.Raising
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization PackedCut Barrier CutBits
noncomputable section

variable {n k c : ℕ} {u v : Cube n → ℝ} {s t a b : ℝ}
variable {w y z : Cube n → ℤ} {p h m : ℤ}

variable {r q d e : ℝ}

/-- Entrywise lower bound on the creation sum with parity. -/
def Floor (u : Cube n → ℝ) (d : ℝ) : Prop :=
  ∀ x, -d * u x ≤ (op n *ᵥ u) x

theorem floor_dot (h : Floor v d) (hu : ∀ x, 0 < u x) :
    -d * (u ⬝ᵥ v) ≤ u ⬝ᵥ (op n *ᵥ v) := by
  simp only [dotProduct,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i) (hu i).le

theorem floor_pair (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x)
    (fu : Floor u d) (fv : Floor v e) :
    -(d+e) * (u ⬝ᵥ v) ≤ 2 * (u ⬝ᵥ (direction n *ᵥ v)) := by
  have h := floor_dot fu hv
  rw [dotProduct_comm v u] at h
  linarith only [pair u v,h,floor_dot fv hu]

theorem compare (ht : 0 < t) (hs : t < s)
    (hu : Good (D t n) u r) (hv : Good (D s n) v q)
    (fu : Floor u d) (fv : Floor v e) :
    2 * (r-q) ≤ (s-t) * (d+e) := by
  have up := hu.pos (site ht n).neg (site ht n).conn
  have vp := hv.pos (site (ht.trans hs) n).neg (site (ht.trans hs) n).conn
  have hpos : 0 < u ⬝ᵥ v :=
    Finset.sum_pos (fun i _ => mul_pos (up i) (vp i)) univ_nonempty
  have he := congrArg (fun w => u ⬝ᵥ w) hv.eig
  change u ⬝ᵥ (D s n *ᵥ v) = u ⬝ᵥ (q • v) at he
  rw [affine s t,add_mulVec,dotProduct_add,smul_mulVec,dotProduct_smul,dotProduct_smul,
    symm_dot (site ht n).dsym,hu.eig,smul_dotProduct] at he
  simp only [smul_eq_mul] at he
  apply le_of_mul_le_mul_right _ hpos
  linarith only [he,mul_le_mul_of_nonneg_left (floor_pair up vp fu fv) (sub_nonneg.mpr hs.le)]

theorem comparison (ht : 0 < t) (hs : t < s)
    (hu : Good (D t n) u r) (hv : Good (D s n) v q)
    (fu : Floor u d) (fv : Floor v d) : r ≤ q + (s-t)*d := by
  linarith only [compare ht hs hu hv fu fv]

theorem one_root
    (h : ∀ t, 0 < t → (D t n).det = 0 →
      ∀ u, Good (D t n) u 0 → Floor u 0) :
    ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 := by
  obtain ⟨hs,hrs⟩ := (firstRoot_least n).1
  obtain ⟨v,hv⟩ := root_witness hs hrs
  refine ⟨firstRoot n,⟨hs,hrs⟩,?_⟩
  rintro t ⟨ht,hrt⟩
  obtain ⟨u,hu⟩ := root_witness ht hrt
  apply same_root ht hu hv
  have up := hu.pos (site ht n).neg (site ht n).conn
  have vp := hv.pos (site hs n).neg (site hs n).conn
  have a : 0 < u ⬝ᵥ (op n *ᵥ v) := by
    refine Finset.sum_pos' (fun i _ => mul_nonneg (up i).le ?_)
      ⟨vac n,mem_univ _,?_⟩
    · simpa using h _ hs hrs v hv i
    · rw [anchor]; exact mul_pos (up _) (vp _)
  have b := floor_dot (h _ ht hrt u hu) vp
  linarith only [a,b,pair u v]

end
end Theory.KitaevCut.Raising
