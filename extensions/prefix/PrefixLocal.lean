import PrefixTriangle

/-!
# Adjacent link correlations and bounds valid at every root
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Prefix
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

theorem part_bridge (ht : 0 < t) (hu : Good (D t n) u 0) (hij : i ≤ j) (hj : j < n) :
    part t u i ⬝ᵥ bridge u j = part t u i ⬝ᵥ part t u j := by
  rw [split_link t u hj,dotProduct_add,part_back ht hu (Nat.lt_succ_of_le hij) hj,add_zero]

theorem neighbors (ht : 0 < t) (hu : Good (D t n) u 0) (hi : i+1 < n) :
    bridge u i ⬝ᵥ bridge u (i+1) = (1+t)*bond t u (i+1)-level t u (i+1) := by
  rw [step t u (show i < n by omega),sub_dotProduct,smul_dotProduct,
    left_dot ht hu hi,sub_dotProduct,part_bridge ht hu le_rfl hi,
    part_bridge ht hu (Nat.le_succ _) hi,part_part ht hu (Nat.lt_succ_self i) hi.le,
    sub_zero,smul_eq_mul,level]

theorem level_upper (ht : 0 < t) (hu : Good (D t n) u 0) (hi : i ≤ n) :
    level t u i ≤ (1+t)*bond t u i-t := by
  rcases hi.eq_or_lt with rfl|hi
  · rw [bond_end hu,level_end hu]; linarith
  cases i with
  | zero => rw [bond_start hu,level_start hu]; linarith
  | succ i =>
    have h : 1 - axis u (i+1) ⬝ᵥ bridge u i - axis u (i+1) ⬝ᵥ bridge u (i+1) +
         bridge u i ⬝ᵥ bridge u (i+1) ≥ 0 :=
      triangle hu.unit (spin_symm _ _) (link_symm _ _) (link_symm _ _)
        (spin_square _ _) (link_square _ _) (link_square _ _)
        (commute_left n i) (commute_right n (i+1)) (commute_pair n i).symm
    rw [right_dot hu (show i < n by omega),left_dot ht hu hi,neighbors ht hu hi] at h
    linarith only [h]

theorem level_lower (hu : Good (D t n) u 0) (i : ℕ) :
    (bond t u i)^2 ≤ level t u i := by
  have h := dot_self_nonneg (part t u i - (bond t u i) • axis u i)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,dotProduct_sub,
    dotProduct_smul,axis_unit hu,dotProduct_comm _ (axis u i)] at h
  simp only [level,bond,smul_eq_mul] at *
  linarith only [h]

theorem bond_range (ht : 0 < t) (hu : Good (D t n) u 0) (hi : i ≤ n) :
    bond t u i ∈ Icc t 1 := by
  have h : level t u i ≤ 1 := by
    rcases hi.eq_or_lt with rfl|hi
    · exact (level_end hu).le
    linarith only [square_link ht hu hi,dot_self_nonneg (back t u (i+1))]
  have h1 := level_lower hu i
  have h2 := level_upper ht hu hi
  have h3 : bond t u i ≤ 1 := by nlinarith [sq_nonneg (bond t u i - 1)]
  have h4 : t ≤ 1 := by
    by_cases hn : n = 0
    · subst n; linarith [bond_start hu,bond_end hu]
    have h5 := square_link ht hu (Nat.pos_of_ne_zero hn)
    rw [level_start hu] at h5
    nlinarith [dot_self_nonneg (back t u (0+1)),sq_nonneg (t-1)]
  refine ⟨?_,h3⟩
  by_contra! hh
  nlinarith only [h1,h2,mul_pos (sub_pos.mpr hh) (sub_pos.mpr (hh.trans_le h4))]

theorem growth (ht : 0 < t) (hu : Good (D t n) u 0) (hi : i < n) :
    level t u (i+1) ≤ level t u i + t^2 := by
  linarith only [recurrence ht hu hi,level_upper ht hu hi]

theorem level_angle (ht : 0 < t) (hu : Good (D t n) u 0) (hi : i ≤ n) :
    4*t*level t u i ≤ (1+t)^2*(bond t u i)^2 := by
  nlinarith only [mul_le_mul_of_nonneg_left (level_upper ht hu hi) ht.le,
    sq_nonneg ((1+t)*bond t u i-2*t)]

end
end Theory.KitaevCut.Prefix
