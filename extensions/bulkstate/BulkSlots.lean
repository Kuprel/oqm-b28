import BulkState

/-! A translated operator on any longer chain, with an explicit length index. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Bulk
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Surface _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
noncomputable def slot (X : Register (n+1)) : (w : ℕ) → ℕ → Register (w+1)
  | 0, _ => if e : n = 0 then e ▸ X else 0
  | w+1, i =>
    if e : n = w+1 then e ▸ X
    else match i with
      | 0 => back (slot X w 0) 1
      | j+1 => front 1 (slot X w j)

theorem slot_self (X : Register (n+1)) (j : ℕ) : slot X n j = X := by
  cases n <;> simp [slot]

theorem slot_zero (X : Register (n+1)) (h : n ≤ m) :
    slot X (m+1) 0 = back (slot X m 0) 1 := by
  rw [slot,dite_eq_right (by omega)]

theorem slot_succ (X : Register (n+1)) (h : n ≤ m) (j : ℕ) :
    slot X (m+1) (j+1) = front 1 (slot X m j) := by
  rw [slot,dite_eq_right (by omega)]

theorem slot_move (X : Register (n+1)) (d i : ℕ) :
    slot X (n+d) i = move 1 X d i := by
  induction d generalizing i with
  | zero => exact slot_self X i
  | succ d ih =>
    change slot X (n+d+1) i = _
    cases i with
    | zero => rw [slot_zero X (by omega),ih,move]
    | succ j => rw [slot_succ X (by omega),ih,move]

theorem slot_back (X : Register (n+1)) (d : ℕ) {i : ℕ} (hi : i ≤ d) :
    slot (back X 1) (n+1+d) i = slot X (n+1+d) i := by
  induction d generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    change slot (back X 1) (n+1) 0 = slot X (n+1) 0
    rw [slot_self,slot_zero X le_rfl,slot_self]
  | succ d ih =>
    change slot (back X 1) (n+1+d+1) i = slot X (n+1+d+1) i
    cases i with
    | zero => rw [slot_zero _ (by omega),slot_zero X (by omega),ih (Nat.zero_le d)]
    | succ i => rw [slot_succ _ (by omega),slot_succ X (by omega),ih (Nat.le_of_succ_le_succ hi)]

theorem slot_front (X : Register (n+1)) (d : ℕ) {i : ℕ} (hi : i ≤ d) :
    slot (front 1 X) (n+1+d) i = slot X (n+1+d) (i+1) := by
  rcases hi.eq_or_lt with rfl | h
  · have aux (j : ℕ) : slot (front 1 X) (n+1+j) j = slot X (n+1+j) (j+1) := by
      induction j with
      | zero =>
        change slot (front 1 X) (n+1) 0 = slot X (n+1) 1
        rw [slot_self,slot_succ X le_rfl,slot_self]
      | succ j ih =>
        change slot (front 1 X) (n+1+j+1) (j+1) = slot X (n+1+j+1) (j+2)
        rw [slot_succ _ (by omega),slot_succ X (by omega),ih]
    exact aux _
  · rw [slot_move,telescope_step X h,← slot_move,slot_back X d h]

end
end Theory.KitaevBlock.Bulk
