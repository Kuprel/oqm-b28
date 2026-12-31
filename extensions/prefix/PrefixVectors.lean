import PrefixSeparate

/-!
# An orthogonal family of two-dimensional subspaces at a zero
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Prefix
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

abbrev Vec (n : ℕ) := Cube n → ℝ

def axis (u : Vec n) (i : ℕ) : Vec n := spin n i *ᵥ u
def part (t : ℝ) (u : Vec n) (i : ℕ) : Vec n := front t n i *ᵥ u
def plane (t : ℝ) (u : Vec n) (i : ℕ) (a b : ℝ) : Vec n :=
  a • axis u i + b • part t u i

variable {u : Vec n}

theorem axis_unit (hu : Good (D t n) u 0) (i : ℕ) : axis u i ⬝ᵥ axis u i = 1 := by
  unfold axis
  rw [← symm_dot (spin_symm n i),mulVec_mulVec,spin_square,one_mulVec,hu.unit]

theorem part_start (t : ℝ) (u : Vec n) : part t u 0 = t • axis u 0 := by
  rw [part,axis,front_start,spin_start,smul_mulVec]

theorem at_root (hu : Good (D t n) u 0) (i : ℕ) :
    rest t n i *ᵥ u = -part t u i := by
  rw [rest,sub_mulVec,kernel hu,zero_sub,part]

theorem part_end (hu : Good (D t n) u 0) : part t u n = axis u n := by
  have h := at_root hu n
  rw [rest_end,neg_mulVec,neg_inj] at h
  exact h.symm

theorem rest_symm (ht : 0 < t) (n i : ℕ) : (rest t n i)ᵀ = rest t n i := by
  rw [rest,transpose_sub,(site ht n).dsym,front_symm]

theorem axis_axis (u : Vec n) (hij : i < j) (hjn : j ≤ n) :
    axis u i ⬝ᵥ axis u j = 0 :=
  opp_inner (spin_symm _ _) (spin_symm _ _) (spin_shifts.spin hij hjn) u

theorem part_axis (t : ℝ) (u : Vec n) (hij : i < j) (hjn : j ≤ n) :
    part t u i ⬝ᵥ axis u j = 0 :=
  opp_inner (front_symm _ _ _) (spin_symm _ _) (spin_shifts.front t hij hjn) u

theorem axis_part (ht : 0 < t) (hu : Good (D t n) u 0) (hij : i < j) (hjn : j ≤ n) :
    axis u i ⬝ᵥ part t u j = 0 := by
  have h := opp_inner (spin_symm _ _) (rest_symm ht _ _) ((rest_shifts t).spin hij hjn) u
  rwa [at_root hu,dotProduct_neg,neg_eq_zero] at h

theorem part_part (ht : 0 < t) (hu : Good (D t n) u 0) (hij : i < j) (hjn : j ≤ n) :
    part t u i ⬝ᵥ part t u j = 0 := by
  have h := opp_inner (front_symm _ _ _) (rest_symm ht _ _) ((rest_shifts t).front t hij hjn) u
  rwa [at_root hu,dotProduct_neg,neg_eq_zero] at h

theorem orthogonal (ht : 0 < t) (hu : Good (D t n) u 0) (hij : i < j) (hjn : j ≤ n)
    (a b r s : ℝ) : plane t u i a b ⬝ᵥ plane t u j r s = 0 := by
  simp only [plane,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    axis_axis u hij hjn,part_axis t u hij hjn,axis_part ht hu hij hjn,part_part ht hu hij hjn,
    smul_zero,add_zero]

end
end Theory.KitaevCut.Prefix
