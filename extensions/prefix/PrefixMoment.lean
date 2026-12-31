import PrefixLink

/-!
# The two independent projections of a link at a root
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Prefix
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def back (t : ℝ) (u : Vec n) (i : ℕ) : Vec n := (1+t) • axis u i - part t u i
def bond (t : ℝ) (u : Vec n) (i : ℕ) := axis u i ⬝ᵥ part t u i
def level (t : ℝ) (u : Vec n) (i : ℕ) := part t u i ⬝ᵥ part t u i

variable {u : Vec n}

theorem back_start (t : ℝ) (u : Vec n) : back t u 0 = axis u 0 := by
  rw [back,part_start,add_smul,one_smul,add_sub_cancel_right]

theorem back_end (hu : Good (D t n) u 0) : back t u n = t • axis u n := by
  rw [back,part_end hu,add_smul,one_smul,add_sub_cancel_left]

theorem bond_start (hu : Good (D t n) u 0) : bond t u 0 = t := by
  rw [bond,part_start,dotProduct_smul,axis_unit hu,smul_eq_mul,mul_one]

theorem bond_end (hu : Good (D t n) u 0) : bond t u n = 1 := by
  rw [bond,part_end hu,axis_unit hu]

theorem level_start (hu : Good (D t n) u 0) : level t u 0 = t^2 := by
  rw [level,part_start,dotProduct_smul,smul_dotProduct,axis_unit hu,
    smul_eq_mul,smul_eq_mul,mul_one,pow_two]

theorem level_end (hu : Good (D t n) u 0) : level t u n = 1 := by
  rw [level,part_end hu,axis_unit hu]

theorem split_link (t : ℝ) (u : Vec n) (hi : i < n) :
    bridge u i = part t u i + back t u (i+1) := by
  rw [step t u hi,back];abel

theorem back_dot (hu : Good (D t n) u 0) (i : ℕ) :
    axis u i ⬝ᵥ back t u i = 1+t - bond t u i := by
  rw [back,dotProduct_sub,dotProduct_smul,axis_unit hu,smul_eq_mul,mul_one,bond]

theorem axis_back (ht : 0 < t) (hu : Good (D t n) u 0) (hij : i < j) (hjn : j ≤ n) :
    axis u i ⬝ᵥ back t u j = 0 := by
  rw [back,dotProduct_sub,dotProduct_smul,axis_axis u hij hjn,axis_part ht hu hij hjn,
    smul_zero,sub_zero]

theorem part_back (ht : 0 < t) (hu : Good (D t n) u 0) (hij : i < j) (hjn : j ≤ n) :
    part t u i ⬝ᵥ back t u j = 0 := by
  rw [back,dotProduct_sub,dotProduct_smul,part_axis t u hij hjn,part_part ht hu hij hjn,
    smul_zero,sub_zero]

theorem left_dot (ht : 0 < t) (hu : Good (D t n) u 0) (hi : i < n) :
    axis u i ⬝ᵥ bridge u i = bond t u i := by
  rw [split_link t u hi,dotProduct_add,axis_back ht hu (Nat.lt_succ_self i) hi,add_zero,bond]

theorem right_dot (hu : Good (D t n) u 0) (hi : i < n) :
    axis u (i+1) ⬝ᵥ bridge u i = 1+t - bond t u (i+1) := by
  rw [split_link t u hi,dotProduct_add,dotProduct_comm _ (part t u i),
    part_axis t u (Nat.lt_succ_self i) hi,zero_add,back_dot hu]

theorem square_link (ht : 0 < t) (hu : Good (D t n) u 0) (hi : i < n) :
    level t u i + back t u (i+1) ⬝ᵥ back t u (i+1) = 1 := by
  have h := bridge_unit hu i
  rw [split_link t u hi,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm (back t u (i+1)) (part t u i),part_back ht hu (Nat.lt_succ_self i) hi,
    add_zero,zero_add] at h
  exact h

theorem recurrence (ht : 0 < t) (hu : Good (D t n) u 0) (hi : i < n) :
    level t u (i+1) + level t u i = 2*(1+t)*bond t u (i+1) - (2+t)*t := by
  have h := square_link ht hu hi
  rw [back,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_smul,
    smul_dotProduct,axis_unit hu,smul_dotProduct,dotProduct_smul,
    dotProduct_comm _ (axis u (i+1))] at h
  simp only [smul_eq_mul,level,bond] at *
  linarith only [h]

end
end Theory.KitaevCut.Prefix
