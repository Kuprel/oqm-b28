import FirstHitAxis

/-! A lower bound on the whole row with exactly one mark of the first kind. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.FirstHit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

theorem loss_axis (n k : ℕ) :
    Contains (((((k+1)*(n+3)):ℕ):Two)*axis (ceiling n k))
      (axis (lossPoly n (k+1))) := by
  induction k with
  | zero =>
    exact ⟨0,by rw [lossPoly,lossPoly,ends_zero,ceiling];simp only [map_add,map_zero,map_natCast,map_mul,pow_zero,zero_add,one_mul];ring1⟩
  | succ k ih =>
    have h := add_contains (mul_contains (axis (Duo.row n)) ih)
      (mul_contains ((2^(n+2):ℕ):Two) (ends_axis n (k+1)))
    have he : (((((k+1+1)*(n+3)):ℕ):Two)*axis (ceiling n (k+1))) =
        axis (Duo.row n) * (((((k+1)*(n+3)):ℕ):Two)*axis (ceiling n k)) +
        ((2^(n+2):ℕ):Two) * (((n+3:ℕ):Two)*axis (Duo.row n)^(k+1)) := by
      simp only [ceiling,map_mul,map_pow,map_natCast]
      push_cast
      ring1
    rw [he,lossPoly,map_add,map_mul,map_mul,map_natCast]
    exact h

theorem first_loss (n k j : ℕ) :
    cell (lossPoly n (k+1)) 0 j ≤ (k+1)*(n+3)*bin2 n k 0 j := by
  have h := contains_cell (loss_axis n k) 0 j
  rwa [nat_cell,axis_coeff,axis_coeff,ceiling_coeff] at h

theorem first_row_lower (n k j : ℕ) :
    (k-j)*bin2 n k 1 j ≤ k*entry n k 1 j := by
  cases k with
  | zero => simp
  | succ k =>
    cases j with
    | zero => simp [first_column]
    | succ j =>
      have hi : (k+1) * cell (lossPoly n (k+1)) 0 j ≤
          (j+1)*bin2 n (k+1) 1 (j+1) := by
        apply le_trans (Nat.mul_le_mul_left _ (first_loss n k j))
        apply le_of_eq
        rw [bin2,bin2,Nat.choose_zero_right,Nat.choose_one_right,pow_succ (n+3)]
        calc
          _ = (2^(n+2)*(n+3)^k*(n+3)*(k+1))*((k+1)*k.choose j) := by ring1
          _ = _ := by rw [Nat.add_one_mul_choose_eq];ring1
      rw [missing_entry] at hi ⊢
      rw [Nat.sub_mul]
      apply Nat.sub_le_of_le_add
      nlinarith only [hi]

end
end Theory.KitaevPauli.Ring.FirstHit
