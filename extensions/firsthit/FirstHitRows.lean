import FirstHitSquare

/-! Extracting the moments of a specified pair of mark counts. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.FirstHit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

def boxCount (n k i j : ℕ) := cell (Duo.row n ^ k) i j

theorem box_eq (n k i j : ℕ) :
    boxCount n k i j = (n+3)^k * k.choose i * k.choose j := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(n+2) by positivity)
  rw [boxCount,← nat_cell,mul_comm _ (Duo.row n ^ k),← ceiling,ceiling_coeff,bin2]
  ring

theorem shift_count (n k i j : ℕ) :
    boxCount n (k+1) (i+1) (j+1) * ((i+1)*(j+1)) =
      (n+3)*(k+1)^2 * boxCount n k i j := by
  rw [box_eq,box_eq,pow_succ]
  calc
    _ = (n+3)^k*(n+3) * ((k+1).choose (i+1)*(i+1)) * ((k+1).choose (j+1)*(j+1)) := by ring
    _ = _ := by rw [← Nat.add_one_mul_choose_eq,← Nat.add_one_mul_choose_eq];ring

theorem idle_count (n k i j : ℕ) :
    (n+3)*(k+1)^2*boxCount n k i j =
      boxCount n (k+1) i j * ((k+1-i)*(k+1-j)) := by
  rw [box_eq,box_eq,pow_succ]
  calc
    _ = (n+3)^k*(n+3) * (k.choose i*(k+1)) * (k.choose j*(k+1)) := by ring
    _ = _ := by rw [Nat.choose_mul_succ_eq,Nat.choose_mul_succ_eq k j];ring

theorem pair_count (n k i j : ℕ) :
    (n+3)*(k+1)^2 * cell (X*(C X*Duo.row n ^ k)) i j =
      boxCount n (k+1) i j * (i*j) := by
  cases i with
  | zero => simp [cell]
  | succ i =>
    rw [cell,coeff_X_mul,coeff_C_mul]
    cases j with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul,shift_count]
      rfl

theorem event_count (n k i j : ℕ) :
    (n+3)*(k+1)^2 * cell (hazard n * Duo.row n ^ k) i j =
      boxCount n (k+1) i j * ((k+1-i)*(k+1-j) + (n+3)*i*j) := by
  rw [show hazard n * Duo.row n ^ k = Duo.row n ^ k +
      ((n+3:ℕ):Two) * (X * (C X * Duo.row n ^ k)) by unfold hazard; ring,
      add_cell,nat_cell,← boxCount]
  calc
    _ = (n+3)*(k+1)^2*boxCount n k i j +
        (n+3)*((n+3)*(k+1)^2*cell (X*(C X*Duo.row n ^ k)) i j) := by ring
    _ = _ := by rw [idle_count,pair_count];ring

def scale (n k i j : ℕ) :=
  (n+3)*(k+1) + ((k+1-i)*(k+1-j) + (n+3)*i*j)

theorem scaled_moment (n k i j : ℕ) :
    (n+3)*(k+1)*(boxCount n (k+1) i j +
      (k+1)*cell (hazard n * Duo.row n ^ k) i j) =
        boxCount n (k+1) i j*scale n k i j := by
  rw [scale,mul_add,mul_add (boxCount _ _ _ _),← event_count]
  ring

end
end Theory.KitaevPauli.Ring.FirstHit
