import ReachGround

/-!
# How the selected site changes under a flip
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Reach
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y u : Vec n}

theorem choose_add (i : ℕ) (x y : Vec n) :
    selectAt i (x+y) = selectAt i x + selectAt i y := by
  funext a
  exact mul_add _ _ _

theorem choose_smul (i : ℕ) (x : Vec n) (a : ℝ) :
    selectAt i (a • x) = a • selectAt i x := by
  funext b
  exact mul_left_comm _ _ _

theorem choose_pos (i : ℕ) (hx : 0 ≤ x) : 0 ≤ selectAt i x :=
  fun a => mul_nonneg (lamp_bounds i a).1 (hx a)

theorem choose_le (i : ℕ) (hx : 0 ≤ x) : selectAt i x ≤ x :=
  fun a => mul_le_of_le_one_left (hx a) (lamp_bounds i a).2

theorem sides_eq {x y : Vec (n+1)} (hu : kept x = kept y) (hd : added x = added y) :
    x = y := by
  funext i
  cases i with
  | inl a => exact congrFun hu a
  | inr a => exact congrFun hd a

theorem T_mask (i : ℕ) (x : Vec n) :
    selectAt (i+1) (T n *ᵥ x) = T n *ᵥ selectAt (i+1) x := by
  cases n with
  | zero => rw [T,one_mulVec,one_mulVec]
  | succ n =>
    apply sides_eq
    · rw [(select_succ ..).1,(halves_T _).1,(halves_T _).1,(select_succ ..).2]
    · rw [(select_succ ..).2,(halves_T _).2,(halves_T _).2,(select_succ ..).1]

theorem J_mask (i : ℕ) (x : Vec n) :
    selectAt (i+2) (J n *ᵥ x) = J n *ᵥ selectAt (i+2) x := by
  cases n with
  | zero => rw [J,one_mulVec,one_mulVec]
  | succ n =>
    apply sides_eq
    · rw [(select_succ ..).1,(halves_J _).1,(halves_J _).1,(select_succ ..).2,T_mask]
    · rw [(select_succ ..).2,(halves_J _).2,(halves_J _).2,(select_succ ..).1,T_mask]

theorem J_bound (i : ℕ) (hx : 0 ≤ x) :
    selectAt i (J n *ᵥ x) ≤ J n *ᵥ selectAt i x + J n *ᵥ x :=
  (choose_le i (J_pos hx)).trans (le_add_of_nonneg_left (J_pos (choose_pos _ hx)))

theorem T_bound (i : ℕ) (hx : 0 ≤ x) :
    selectAt i (T n *ᵥ x) ≤ T n *ᵥ selectAt i x + T n *ᵥ x :=
  (choose_le i (T_pos hx)).trans (le_add_of_nonneg_left (T_pos (choose_pos _ hx)))

theorem pair_pos (i : ℕ) (hx : 0 ≤ x) : 0 ≤ pair i x := move_pos J J_pos _ hx

theorem pair0 (x : Vec n) : pair 0 x = J n *ᵥ x :=
  move_start J (by rw [J]) x

theorem bit0 (x : Vec n) : bit 0 x = T n *ᵥ x :=
  move_start T (by rw [T]) x

theorem pair_succ (i : ℕ) (x : Vec (n+1)) :
    kept (pair (i+1) x) = pair i (kept x) ∧
    added (pair (i+1) x) = pair i (added x) := move_rest J i x

theorem bit_succ (i : ℕ) (x : Vec (n+1)) :
    kept (bit (i+1) x) = bit i (kept x) ∧
    added (bit (i+1) x) = bit i (added x) := move_rest T i x

theorem sc_top (c : ℝ) (x : Vec (n+1)) : kept (c • x) = c • kept x := rfl
theorem sc_bot (c : ℝ) (x : Vec (n+1)) : added (c • x) = c • added x := rfl

end
end Theory.KitaevCut.Reach
