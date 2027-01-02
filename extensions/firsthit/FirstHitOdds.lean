import FirstHitRows

/-! An odds bound for the loss at every pair of positive counts. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.FirstHit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

theorem series_cell (n k i j : ℕ) :
    (k+2)*(n+3)*(k+1)*boxCount n (k+1) i j ≤
      cell (series n (k+1)) i j * scale n k i j := by
  rcases Nat.eq_zero_or_pos (boxCount n (k+1) i j) with h|h
  · simp [h]
  have hi := Nat.mul_le_mul_left ((n+3)*(k+1)) (square_bound n k i j)
  rw [← boxCount] at hi
  apply Nat.le_of_mul_le_mul_left _ h
  calc
    _ = (n+3)*(k+1)*((k+2) * boxCount n (k+1) i j ^2) := by ring
    _ ≤ _ := hi
    _ = cell (series n (k+1)) i j * ((n+3)*(k+1)*
        (boxCount n (k+1) i j + (k+1)*cell (hazard n * Duo.row n ^ k) i j)) := by ring
    _ = _ := by rw [scaled_moment];ring

theorem loss_cell (n k i j : ℕ) :
    ((i+1)*(j+1))*((n+3)*(k+1))*bin2 n (k+2) (i+1) (j+1) ≤
      (k+2)*scale n k i j * cell (lossPoly n (k+2)) i j := by
  have he : bin2 n (k+2) (i+1) (j+1) =
      2^(n+2)*boxCount n (k+1+1) (i+1) (j+1) := by rw [box_eq,bin2];ring
  have h := contains_cell (series_bound n (k+1)) i j
  rw [← Nat.cast_mul,nat_cell] at h
  rw [he]
  calc
    _ = ((n+3)*(k+1))*2^(n+2)*(boxCount n (k+1+1) (i+1) (j+1)*((i+1)*(j+1))) := by ring
    _ = (k+2)*((n+3)*2^(n+2))*((k+2)*(n+3)*(k+1)*boxCount n (k+1) i j) := by
      rw [shift_count]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (series_cell n k i j)
    _ = (k+2)*scale n k i j * ((n+3)*2^(n+2)*cell (series n (k+1)) i j) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem scale_id (n k : ℕ) (hi : i ≤ k+1) (hj : j ≤ k+1) :
    (k+2)*scale n k i j =
      (i+1)*(j+1)*((n+3)*(k+1)) + (n+3+(k+2))*(k+2-(i+1))*(k+2-(j+1)) := by
  rw [scale]
  zify [hi,hj,show i+1 ≤ k+2 by omega,show j+1 ≤ k+2 by omega]
  ring

theorem odds_bound (n k i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    i*j*((n+3)*(k-1))*entry n k i j ≤
      (n+3+k)*(k-i)*(k-j)*(bin2 n k i j-entry n k i j) := by
  rcases k with _|_|k
  · simp
  · simp
  rcases i with _|i
  · simp
  rcases j with _|j
  · simp
  have h := loss_cell n k i j
  rw [scale_id n k (show i ≤ k+1 by omega) (show j ≤ k+1 by omega), missing_entry,
      mul_add,add_mul _ _ (cell (lossPoly n (k+2)) i j)] at h
  rw [missing_entry,Nat.add_sub_cancel_left,show k+1+1-1 = k+1 by omega]
  rw [add_comm _ ((n+3+(k+2))*(k+2-(i+1))*(k+2-(j+1)) * cell (lossPoly n (k+2)) i j)] at h
  exact Nat.le_of_add_le_add_right h

end
end Theory.KitaevPauli.Ring.FirstHit
