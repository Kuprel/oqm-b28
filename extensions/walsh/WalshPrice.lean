import WalshCompare

/-!
# Sensitivity of each entry of the square to a change in the coupling
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Walsh
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open LogRatio

theorem price_diff (ht : 0 < t) (htr : t < r) (hr : r ≤ 1) (x : Cube n) :
    |price r n x - price t n x| ≤ 3*(r-t)*(n+1:ℝ) := by
  induction n with
  | zero =>
    change |(r-1)^2/2 - (t-1)^2/2| ≤ _
    rw [Nat.cast_zero]
    apply abs_le.mpr
    constructor <;> nlinarith
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one]
    cases x with
    | inl x =>
      change |price r n x + r^2/2 - (price t n x + t^2/2)| ≤ _
      obtain ⟨h,g⟩ := abs_le.mp (ih x)
      apply abs_le.mpr
      constructor <;> nlinarith
    | inr x =>
      change |price r n x + r^2/2 + 2*(1+r) - (if n = 0 then 2 else 0) -
        (price t n x + t^2/2 + 2*(1+t) - (if n = 0 then 2 else 0))| ≤ _
      obtain ⟨h,g⟩ := abs_le.mp (ih x)
      apply abs_le.mpr
      constructor <;> nlinarith

theorem rate_diff (r t : ℝ) (j : ℕ) (x : Cube n) :
    rate r n j x - rate t n j x = r-t := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      cases x with
      | inl x => exact ih j x
      | inr x =>
        change rate r n j x + (if j = 0 then 2 else 0) -
          (rate t n j x + (if j = 0 then 2 else 0)) = _
        rw [add_sub_add_right_eq_sub,ih]

theorem outgoing_diff (r t : ℝ) (y : Vec n) (x : Cube n) :
    outgoing r n y x - outgoing t n y x =
      (r-t)*(∑ i ∈ range n, y (LogRatio.edge n i x)) := by
  unfold outgoing
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_mul,rate_diff]

theorem edge_flip (n i : ℕ) (x : Cube n) :
    LogRatio.edge n i x = FarSign.flip n i (FarSign.flip n (i+1) x) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero =>
      cases x with
      | inl x => exact congrArg Sum.inr (FarSign.flip_first n x).symm
      | inr x => exact congrArg Sum.inl (FarSign.flip_first n x).symm
    | succ i =>
      cases x with
      | inl x => exact congrArg Sum.inl (ih i x)
      | inr x => exact congrArg Sum.inr (ih i x)

end
end Theory.KitaevCut.Walsh
