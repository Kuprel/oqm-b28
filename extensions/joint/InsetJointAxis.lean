import InsetJointInterpolation

/-!
# The thirteen intervals of run lengths

The final interval is constant. Its successor is the same interval,
so the matching conditions include the constant tail.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

def start : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | 6 => 9
  | 7 => 14
  | 8 => 23
  | 9 => 39
  | 10 => 68
  | 11 => 121
  | _ => 225

def span : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 2
  | 6 => 4
  | 7 => 8
  | 8 => 15
  | 9 => 28
  | 10 => 52
  | 11 => 103
  | _ => 0

def slot (n : ℕ) : ℕ :=
  if n < 1 then 0 else
  if n < 2 then 1 else
  if n < 3 then 2 else
  if n < 4 then 3 else
  if n < 6 then 4 else
  if n < 9 then 5 else
  if n < 14 then 6 else
  if n < 23 then 7 else
  if n < 39 then 8 else
  if n < 68 then 9 else
  if n < 121 then 10 else
  if n < 225 then 11 else
  12

def offset (n : ℕ) := min (n-start (slot n)) (span (slot n))
def successor (k : ℕ) := min (k+1) 12

def Located (n : ℕ) : Prop :=
  slot n ≤ 12 ∧ start (slot n) ≤ n ∧ (start (slot n) = 0 ↔ n = 0) ∧
    ((slot (n+1) = slot n ∧ offset (n+1) = offset n+1) ∨
     (slot (n+1) = successor (slot n) ∧ offset n = span (slot n) ∧ offset (n+1) = 0))

instance (n : ℕ) : Decidable (Located n) := by unfold Located; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem first_slots : (List.range 225).all (fun i => decide (Located i)) = true := by
  decide +kernel

theorem past {n : ℕ} (h : 225 ≤ n) : slot n = 12 := by
  unfold slot
  repeat rw [ite_eq_right (by omega)]

theorem located (n : ℕ) : Located n := by
  rcases lt_or_ge n 225 with h | h
  · have ht := List.all_eq_true.mp first_slots n (List.mem_range.mpr h)
    exact of_decide_eq_true ht
  · have h' : 225 ≤ n+1 := by omega
    have hz : n ≠ 0 := by omega
    simp [Located,offset,past h,past h',successor,span,start,hz]
    exact h

theorem within (n : ℕ) : offset n ≤ span (slot n) := min_le_right ..

end
end Theory.KitaevCut.Inset.Joint
