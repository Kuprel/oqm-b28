import SlideCopy

/-!
# Reflection of a zero insertion under the Walsh transform
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Slide
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix Walsh
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem walsh_left (x : Vec n) : walsh (slot false 0 x) = flat (walsh x) := by
  have h : walsh (0 : Vec n) = 0 := by simpa using walsh_scale x 0
  have ht : twist (0 : Vec n) = 0 := by simpa using twist_scale x 0
  rw [left_0,walsh_next,keep_pair,add_pair,h,ht,add_zero]

theorem walsh_slot (hi : i ≤ n) (x : Vec n) :
    walsh (slot false i x) = copyAt (n-i) (walsh x) := by
  induction n generalizing i with
  | zero =>
    obtain rfl := Nat.le_zero.mp hi
    rw [walsh_left,Nat.sub_zero,copy_last]
  | succ n ih =>
    cases i with
    | zero => rw [walsh_left,Nat.sub_zero,copy_last]
    | succ i =>
      have hl : i ≤ n := Nat.le_of_succ_le_succ hi
      rw [walsh_next,keep_slot,add_slot,ih hl,ih hl,Nat.succ_sub_succ,walsh_next x,
          copy_add,copy_flat (Nat.sub_le n i),copy_twist (Nat.sub_le n i)]

theorem slot_nonneg (b : Bool) (hi : i ≤ n) {x : Vec n} (hx : ∀ j, 0 ≤ x j)
    (j : Cube (n+1)) : 0 ≤ slot b i x j := by
  induction n generalizing i with
  | zero =>
    obtain rfl := Nat.le_zero.mp hi
    cases b <;> cases j <;> first | exact le_rfl | exact hx _
  | succ n ih =>
    cases i with
    | zero => cases b <;> cases j <;> first | exact le_rfl | exact hx _
    | succ i =>
      cases j with
      | inl j => exact ih (Nat.le_of_succ_le_succ hi) (x := kept x) (fun k => hx (Sum.inl k)) j
      | inr j => exact ih (Nat.le_of_succ_le_succ hi) (x := added x) (fun k => hx (Sum.inr k)) j

theorem copy_nonneg (hi : i ≤ n) {x : Vec n} (hx : ∀ j, 0 ≤ x j) (j : Cube (n+1)) :
    0 ≤ copyAt i x j :=
  add_nonneg (slot_nonneg false hi hx j) (slot_nonneg true hi (x := shift i x) (fun _ => hx _) j)

theorem slot_below (hi : i ≤ n) {u : Vec n} (ht : 0 < t) (hu : Good (D t n) u s) :
    Below (slot false i u) (slot false i u) := by
  intro j
  rw [walsh_slot hi]
  exact (abs_of_nonneg (copy_nonneg (Nat.sub_le n i)
    (fun a => (ground_pos ht hu a).le) j)).le

end
end Theory.KitaevCut.Slide
