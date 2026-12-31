import ReachMask

/-!
# The two possible locations of a move touching a prescribed site
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Reach
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y : Vec n}

def fare (x : Vec n) : ℕ → Vec n
  | 0 => pair 0 x
  | i+1 => pair i x + pair (i+1) x

def fee (x : Vec n) : ℕ → Vec n
  | 0 => 0
  | 1 => pair 1 x
  | i+2 => pair (i+1) x + pair (i+2) x

theorem fare_pos (i : ℕ) (hx : 0 ≤ x) : 0 ≤ fare x i := by
  cases i with
  | zero => exact pair_pos _ hx
  | succ i => exact add_nonneg (pair_pos _ hx) (pair_pos _ hx)

theorem fee_le (i : ℕ) (hx : 0 ≤ x) : fee x i ≤ fare x i := by
  match i with
  | 0 => exact pair_pos _ hx
  | 1 => exact le_add_of_nonneg_left (pair_pos _ hx)
  | _+2 => exact le_rfl

theorem fee_pos (i : ℕ) (hx : 0 ≤ x) : 0 ≤ fee x i := by
  match i with
  | 0 => exact le_rfl
  | 1 => exact pair_pos _ hx
  | _+2 => exact add_nonneg (pair_pos _ hx) (pair_pos _ hx)

theorem fare_next (v : Vec (n+1)) (i : ℕ) :
    kept (fare v (i+1)) = fare (kept v) i + (if i = 0 then T n *ᵥ added v else 0) ∧
    added (fare v (i+1)) = fare (added v) i + (if i = 0 then T n *ᵥ kept v else 0) := by
  cases i with
  | zero =>
    simp only [fare,pair0,sum_kept,sum_added,(halves_J _).1,(halves_J _).2,
      (pair_succ ..).1,(pair_succ ..).2]
    exact ⟨add_comm _ _,add_comm _ _⟩
  | succ i =>
    simp only [fare,sum_kept,sum_added,(pair_succ ..).1,(pair_succ ..).2,
      Nat.succ_ne_zero,ite_false,add_zero,and_self]

theorem fee_next (v : Vec (n+1)) (i : ℕ) :
    kept (fee v (i+1)) = fee (kept v) i + (if i < 2 then J n *ᵥ kept v else 0) ∧
    added (fee v (i+1)) = fee (added v) i + (if i < 2 then J n *ᵥ added v else 0) := by
  match i with
  | 0 =>
    simp only [fee,(pair_succ ..).1,(pair_succ ..).2,pair0,zero_add,
      ite_eq_left (show 0 < (2:ℕ) by decide),and_self]
  | 1 =>
    simp only [fee,sum_kept,sum_added,(pair_succ ..).1,(pair_succ ..).2,pair0,
      ite_eq_left (show 1 < (2:ℕ) by decide)]
    exact ⟨add_comm _ _,add_comm _ _⟩
  | i+2 =>
    simp only [fee,sum_kept,sum_added,(pair_succ ..).1,(pair_succ ..).2,
      ite_eq_right (show ¬i+2 < 2 by omega),add_zero,and_self]

theorem T_fee (i : ℕ) (hx : 0 ≤ x) :
    selectAt i (T n *ᵥ x) ≤ T n *ᵥ selectAt i x + (if i = 0 then T n *ᵥ x else 0) := by
  cases i with
  | zero => exact T_bound 0 hx
  | succ i => rw [T_mask,ite_eq_right i.succ_ne_zero,add_zero]

theorem J_fee (i : ℕ) (hx : 0 ≤ x) :
    selectAt i (J n *ᵥ x) ≤ J n *ᵥ selectAt i x + (if i < 2 then J n *ᵥ x else 0) := by
  by_cases h : i < 2
  · rw [ite_eq_left h]
    exact J_bound i hx
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    rw [ite_eq_right h,add_zero,Nat.add_comm 2,J_mask]

end
end Theory.KitaevCut.Reach
